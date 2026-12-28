#!/usr/bin/env python3
"""Check the dedicated TP01 1.0.0 ZIP, complete Git bundle and release repository.

This is a byte and structure check for the initial release. Use a reference copy
you trust. No code is checked out or executed from an archive. It is normal for
a repository with later history to fail this single-commit check.
"""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import argparse
from datetime import datetime, timezone
import json
import os
import re
import stat
import struct
import subprocess
import sys
import zlib

sys.dont_write_bytecode=True
from alignment import R, need, digest
from inventory import files, generate

LABEL='TP01 research archive <archive@tp01.invalid>'
BRANCH='refs/heads/main'
TAG='refs/tags/v1.0.0'
PREFIX='tp01-machine-proof-epistemology-1.0.0/'
MESSAGE='Publish the bilingual TP01 study and replay evidence'
TAG_MESSAGE='TP01 1.0.0. English manuscript and Chinese research archive.'


def git(where, *args, data=None):
    env={k:v for k,v in os.environ.items() if not k.startswith('GIT_')}
    env.update(GIT_CONFIG_NOSYSTEM='1',GIT_CONFIG_GLOBAL=os.devnull,GIT_NO_REPLACE_OBJECTS='1',
               GIT_ALLOW_PROTOCOL='file',GIT_TERMINAL_PROMPT='0',LC_ALL='C')
    cmd=['git','-C',str(where),'-c','core.hooksPath='+os.devnull,*args]
    p=subprocess.run(cmd,input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env)
    if p.returncode:
        raise ValueError((args[0],p.stderr.decode(errors='replace')[:512]))
    return p.stdout


def check_zip(path, contents):
    directories={p.as_posix()+'/' for name in contents for p in Path(name).parents if p!=Path('.')}
    complete={PREFIX+x for x in set(contents)|directories|{''}}
    data=path.read_bytes()
    with ZipFile(path) as archive:
        need(archive.start_dir>0 and re.fullmatch(b'[0-9a-f]{40}',archive.comment),'ZIP identifier')
        info=archive.infolist()
        need(len(info)==len(complete) and {r.filename for r in info}==complete,'ZIP file list')
        # The dedicated git archive has no comments on members, no data
        # descriptors, and a single UTC timestamp as its only extra field.
        end=struct.pack('<4sHHHHIIH',b'PK\x05\x06',0,0,len(info),len(info),
                        len(data)-62-archive.start_dir,archive.start_dir,40)
        need(data[-62:]==end+archive.comment,'ZIP boundary')
        local, central=0, archive.start_dir
        stamp=info[0].extra
        need(len(stamp)==9 and stamp[:5]==b'UT\x05\x00\x01','ZIP timestamp field')
        utc=datetime.fromtimestamp(int.from_bytes(stamp[5:],'little'),timezone.utc)
        dos_time=(utc.hour<<11)|(utc.minute<<5)|(utc.second//2)
        dos_date=((utc.year-1980)<<9)|(utc.month<<5)|utc.day
        for row in info:
            name=row.filename.removeprefix(PREFIX)
            mode=row.external_attr>>16
            need(not row.comment and not row.flag_bits&1 and not stat.S_ISLNK(mode),'Unsafe ZIP metadata')
            filename=row.filename.encode('ascii')
            need(row.compress_type in (0,8) and row.extra==stamp and row.internal_attr in (0,1),
                 'Unexpected ZIP field')
            fields=(10,0,row.compress_type,dos_time,dos_date,row.CRC,row.compress_size,row.file_size,
                    len(filename),len(stamp))
            header=struct.pack('<4s5H3I2H',b'PK\x03\x04',*fields)+filename+stamp
            index=struct.pack('<4s6H3I5H2I',b'PK\x01\x02',0,*fields,0,0,row.internal_attr,
                              16 if row.is_dir() else 0,local)+filename+stamp
            need(row.header_offset==local and data[local:local+len(header)]==header and
                 data[central:central+len(index)]==index,'Unexpected ZIP member metadata')
            central+=len(index)
            local+=len(header)
            payload=data[local:local+row.compress_size]
            local+=row.compress_size
            if row.is_dir():
                need(not (row.file_size or payload or row.CRC or row.compress_type) and
                     (not name or name in directories),'Directory metadata')
            else:
                need(stat.S_IFMT(mode) in (0,stat.S_IFREG) and not (mode & 0o111),name)
                need(row.file_size==len(contents[name]) and archive.read(row)==contents[name],name)
                if row.compress_type==8:
                    stream=zlib.decompressobj(-15)
                    need(stream.decompress(payload,row.file_size+1)==contents[name] and stream.eof and
                         not stream.unused_data and not stream.unconsumed_tail,'ZIP compressed stream')
                else:
                    need(payload==contents[name],name)
        need(local==archive.start_dir and central==len(data)-62,'Unexpected data between ZIP records')
        return {'commit':archive.comment.decode(),'members':len(info),'files':len(contents),'sha256':digest(path)}


def inspect_history(repo,contents):
    def string(*args):
        return git(repo,*args).decode().strip()
    heads=dict(line.split(' ',1) for line in string('for-each-ref','--format=%(refname) %(objectname)').splitlines())
    need({BRANCH,TAG}<=heads.keys() and set(heads)<={BRANCH,TAG,'refs/remotes/origin/main','refs/remotes/origin/HEAD'},
         'Release refs')
    commit,tag=heads[BRANCH],heads[TAG]
    need(all(obj==commit for name,obj in heads.items() if name!=TAG),'Unexpected branch')
    need(string('rev-parse','HEAD')==commit and string('rev-parse',TAG+'^{commit}')==commit,
         'Main, HEAD and version tag')
    need(string('rev-list','--count','--all')=='1','Unexpected history')
    root=string('rev-parse',commit+'^{tree}')
    names=set()
    types={commit:'commit',tag:'tag',root:'tree'}
    blobs={}
    for entry in git(repo,'ls-tree','-r','-t','--full-tree','-z',commit).split(b'\0'):
        if not entry:
            continue
        head,raw=entry.split(b'\t',1)
        mode,kind,key=head.decode().split()
        name=raw.decode()
        need((mode,kind) in {('100644','blob'),('040000','tree')},name)
        need(key not in types or types[key]==kind,key)
        types[key]=kind
        if kind=='blob':
            need(name in contents and name not in names,name)
            names.add(name)
            need(blobs.setdefault(key,contents[name])==contents[name],name)
        else:
            need(any(p.startswith(name+'/') for p in contents),name)
    need(names==set(contents),'Git file list')
    reach=set(string('rev-list','--objects','--all','--no-object-names').splitlines())
    need(reach==types.keys(),'Reachability')
    # Read every object, including any objects absent from the public refs.
    raw=git(repo,'cat-file','--batch-all-objects','--batch')
    pos=0
    seen=set()
    counts=Counter()
    label=re.escape(LABEL)
    date=r'[0-9]+ \+0000'
    while pos<len(raw):
        end=raw.index(b'\n',pos)
        key,kind,size=raw[pos:end].decode().split()
        pos=end+1
        need(key not in seen and types.get(key)==kind,'Duplicate, unknown or unreachable Git object')
        seen.add(key)
        counts[kind]+=1
        payload=raw[pos:pos+int(size)]
        pos+=int(size)
        need(raw[pos:pos+1]==b'\n','Truncated object')
        pos+=1
        if kind=='blob':
            need(payload==blobs[key],'Unexpected blob content')
        elif kind=='commit':
            pattern=(f'tree {root}\nauthor {label} {date}\ncommitter {label} {date}\n\n'+
                     re.escape(MESSAGE)+'\n')
            need(re.fullmatch(pattern,payload.decode()),'Unexpected commit metadata')
        elif kind=='tag':
            pattern=(f'object {commit}\ntype commit\ntag v1.0.0\ntagger {label} {date}\n\n'+
                     re.escape(TAG_MESSAGE)+'\n')
            need(re.fullmatch(pattern,payload.decode()),'Unexpected tag metadata')
        else:
            # Tree paths, modes, object IDs and membership were checked above
            # by ls-tree, and the Git object encoding is checked by fsck.
            need(kind=='tree' and payload,'Unknown object')
    need(seen==reach,'Incomplete object collection')
    need(not git(repo,'fsck','--strict','--full','--no-reflogs','--unreachable').strip(),'Git fsck')
    return {'commit':commit,'tree':root,'tag_object':tag,'files':len(names),
            'objects':dict(sorted(counts.items())),'total_objects':len(seen)}


def check_bundle(path,contents):
    raw=path.read_bytes()
    header,sep,pack=raw.partition(b'\n\n')
    need(sep and header.startswith(b'# v2 git bundle\n') and pack.startswith(b'PACK'),'Expected v2 release bundle')
    lines=header.decode().splitlines()[1:]
    refs={r.split()[1]:r.split()[0] for r in lines}
    need(len(lines)==len(refs)==3 and set(refs)=={BRANCH,TAG,'HEAD'} and refs['HEAD']==refs[BRANCH] and
         all(re.fullmatch('[0-9a-f]{40}',v) for v in refs.values()) and all(s==v+' '+k for s,(k,v) in zip(lines,refs.items())),
         'Unexpected refs or prerequisites')
    with TemporaryDirectory(prefix='tp01-objects-') as tmp:
        d=Path(tmp)
        git(d,'init','--bare','-b','main','.')
        git(d,'bundle','verify',str(path.resolve()))
        git(d,'index-pack','--stdin','--strict',data=pack)
        installed=list((d/'objects/pack').glob('*.pack'))
        need(len(installed)==1 and installed[0].read_bytes()==pack,'Trailing or modified pack data')
        for ref in (BRANCH,TAG):
            git(d,'update-ref',ref,refs[ref])
        stats=inspect_history(d,contents)
        need(int.from_bytes(pack[8:12],'big')==stats['total_objects'],'Packed object count')
    return stats


def main(opts):
    generate()
    content={f:(R/f).read_bytes() for f in files()}
    report={}
    if opts.repository:
        report['repository']=inspect_history(opts.repository,content)
    if opts.bundle:
        report['bundle']=check_bundle(opts.bundle,content)
        if opts.repository:
            need(report['repository']==report['bundle'],'Git histories differ')
        report['bundle_sha256']=digest(opts.bundle)
    if opts.zip:
        report['zip']=check_zip(opts.zip,content)
    ids={item['commit'] for item in report.values() if isinstance(item,dict)}
    if opts.commit:
        ids.add(opts.commit)
    need(len(ids)==1 and report,'Supply a matching bundle, ZIP or repository')
    print(json.dumps(report,indent=2,sort_keys=True))
    return report


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--repository',type=Path,help='The clean one-commit repository, including the annotated tag')
    cli.add_argument('--bundle',type=Path,help='Original complete Git bundle')
    cli.add_argument('--zip',type=Path,help='Dedicated release ZIP made by git archive')
    cli.add_argument('--commit',help='Optional independently obtained full commit ID')
    main(cli.parse_args())
