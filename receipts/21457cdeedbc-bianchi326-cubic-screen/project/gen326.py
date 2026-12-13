import ast,pathlib
tables=[]
for line in pathlib.Path('vectors326.txt').read_text().splitlines():
 if line.startswith('ROWS'):
  _,tail=line.replace('~','').split(' [[',1)
  cols,flags=tail.split(']] [')
  rows=list(dict.fromkeys((tuple(c),v) for c,v in zip(ast.literal_eval('[['+cols+']]'),ast.literal_eval('['+flags))))
  tables.append('['+','.join('('+str(list(c))+','+str(v)+')' for c,v in rows)+']')
s=pathlib.Path('template326').read_text(encoding='utf8')
pathlib.Path('Bianchi326.lean').write_text(s.replace('ROWS3',tables[0]).replace('ROWS5',tables[1]),encoding='utf8')
