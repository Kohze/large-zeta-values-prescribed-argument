"""Build the manuscripts and check page layout. Requires XeLaTeX, Poppler, PyMuPDF and Pillow."""
from pathlib import Path
import shutil, subprocess as sp, re, sys, os, json
from concurrent.futures import ThreadPoolExecutor
import pymupdf as fitz
from PIL import Image,ImageDraw
root=Path(__file__).resolve().parent
def build(d):
    src=root/d
    tex=next(src.glob('*-*.tex'))
    stem=tex.stem
    temp=root/'build'/d
    temp.mkdir(parents=True,exist_ok=True)
    env={**os.environ,'SOURCE_DATE_EPOCH':'1797292800','FORCE_SOURCE_DATE':'1'}
    passes=3
    if '--fast' in sys.argv:passes=2
    for i in range(passes):
        run=sp.run(['xelatex','-interaction=nonstopmode','-halt-on-error','-file-line-error',f'-output-directory={temp}',tex.name],cwd=src,stdout=sp.PIPE,stderr=sp.STDOUT,env=env)
        msg=run.stdout.decode('utf-8','replace')
        (temp/f'pass{i}.txt').write_text(msg,encoding='utf-8')
        if run.returncode:
            print(msg[-1600:])
            raise RuntimeError(f'XeLaTeX {d}, pass {i}')
    warnings=[x for x in msg.splitlines() if re.search('Warning|Overfull|Missing character|undefined|Rerun|Underfull',x)]
    print(d,warnings[:40])
    pdf=temp/(stem+'.pdf')
    shutil.copyfile(pdf,src/pdf.name)
    doc=fitz.open(pdf)
    assert 'Robin Gounder' in doc.metadata['author'] and 'Samuel Schmidt' in doc.metadata['author']
    body='\n'.join(p.get_text() for p in doc)
    (temp/'text.txt').write_text(body,encoding='utf-8')
    report=[]
    for p in doc:
        boxes=[b[:4] for b in p.get_text('blocks') if b[1]<p.rect.height-66]
        report.append([p.number+1,len(p.get_text()),*[round(fn(b[j] for b in boxes),1) for j,fn in enumerate([min,min,max,max])]])
    print(d,'pages',len(doc),'links',sum(len(p.get_links()) for p in doc),'bad?', '??' in body,'outliers',[r for r in report if r[2]<55 or r[4]>p.rect.width-55 or r[1]<550])
    (temp/'boxes.json').write_text(json.dumps(report),encoding='utf-8')
    if '--fast' in sys.argv:return
    sp.run(['pdftoppm','-scale-to','1230','-png',pdf,'page'],cwd=temp,check=True)
    w,h=285,402
    for offset in range(0,len(doc),12):
        contacts=Image.new('RGB',(4*(w+6),3*(h+6)),'#d7dbe0')
        for n in range(offset,min(offset+12,len(doc))):
            im=Image.open(temp/('page-'+str(n+1).zfill(len(str(len(doc))))+'.png'))
            im.thumbnail((w,h),Image.Resampling.LANCZOS)
            contacts.paste(im,((n%4)*(w+6)+3,((n-offset)//4)*(h+6)+3))
        contacts.save(temp/f'sheet-{offset//12+1}.png')
all_dirs=[d for d in ['gcd','logic','angle','supplement'] if (root/d).is_dir()]
dirs=[d for d in all_dirs if d in sys.argv] or all_dirs
with ThreadPoolExecutor(2) as pool:list(pool.map(build,dirs))
