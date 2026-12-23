import re
t=open("lab/Planted.lean",encoding="utf-8").read().split("\n"); names=open("lab/names.txt").read().split(); red={}
for m in re.finditer(r":(\d+):\d+: error",open("planted.log",encoding="utf-8").read()):
    k=next((re.match(r"theorem ([\w']+)",l).group(1) for l in reversed(t[:int(m.group(1))]) if l.startswith("theorem ")),"HEAD"); red[k]=red.get(k,0)+1
print("PLANTED red",len(red),"of",len(names),"| green:",[n for n in names if n not in red],"| other:",[k for k in red if k not in names])
