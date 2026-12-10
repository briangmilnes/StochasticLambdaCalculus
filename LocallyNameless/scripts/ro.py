# Regenerates sections 2 and 5 of ../ReadingOrder.md from ro_template.md,
# filling in line numbers and theorem counts read from the Lean sources.
# Usage: python3 LocallyNameless/scripts/ro.py
import re, os
R=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/'
B=R+'LocallyNameless/'
F={'V':'LibVar','E':'LibEnv','R':'LibRelation','LN':'LibLN','LD':'Models/Lambda/Lambda_Definitions','LI':'Models/Lambda/Lambda_Infrastructure',
 'LC':'Models/Lambda/Lambda_ChurchRosser','BD':'Models/BigStep/BigStep_Definitions','BI':'Models/BigStep/BigStep_Infrastructure',
 'BE':'Models/BigStep/BigStep_Equivalence','SD':'Models/STLC_Core/STLC_Core_Definitions','SI':'Models/STLC_Core/STLC_Core_Infrastructure',
 'SS':'Models/STLC_Core/STLC_Core_Soundness','SF':'Models/STLC_Core/STLC_Core_FullBeta','SA':'Models/STLC_Core/STLC_Core_Adequacy',
 'SY':'Models/STLC_Core/STLC_Core_Safety','XD':'Models/STLC_Exn/STLC_Exn_Definitions','XI':'Models/STLC_Exn/STLC_Exn_Infrastructure',
 'XS':'Models/STLC_Exn/STLC_Exn_Soundness','K':'Models/ISK/ISK_Confluence','LL':'LibList',
 'DD':'Models/STLC_Data/STLC_Data_Definitions','DI':'Models/STLC_Data/STLC_Data_Infrastructure','DS':'Models/STLC_Data/STLC_Data_Soundness',
 'RD':'Models/STLC_Ref/STLC_Ref_Definitions','RI':'Models/STLC_Ref/STLC_Ref_Infrastructure','RC':'Models/STLC_Ref/STLC_Ref_Soundness_Common','RS':'Models/STLC_Ref/STLC_Ref_Soundness_Small',
 'CD':'Models/CPS/CPS_Definitions','CI':'Models/CPS/CPS_Infrastructure','CC':'Models/CPS/CPS_Correctness',
 'FD':'Models/Fsub/Fsub_Definitions','FI':'Models/Fsub/Fsub_Infrastructure','FS':'Models/Fsub/Fsub_Soundness','FP':'Models/Fsub/Fsub_Part1A',
 'OD':'Models/CoC/CoC_Definitions','OI':'Models/CoC/CoC_Infrastructure','OB':'Models/CoC/CoC_BetaStar','OR':'Models/CoC/CoC_ChurchRosser','OC':'Models/CoC/CoC_Conversion','OP':'Models/CoC/CoC_Preservation',
 'MD':'Models/ML/ML_Definitions','MI':'Models/ML/ML_Infrastructure','MS':'Models/ML/ML_Soundness'}
idx={}; lines={}; thms={}
pat=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma|def|inductive|abbrev|structure|instance|alias)\s+([^\s({:]+)')
for k,f in F.items():
    L=open(B+f+'.lean').read().split('\n')
    lines[k]=len(L)-1 if L[-1]=='' else len(L)
    thms[k]=sum(1 for l in L if re.match(r'^\s*(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s',l))
    d={}
    for i,l in enumerate(L,1):
        m=pat.match(l)
        if m and m.group(1) not in d: d[m.group(1)]=i
    idx[k]=d
def sub(t):
    def r(m):
        k,n=m.group(1),m.group(2)
        return f'`{n}` (line {idx[k][n]})'
    t=re.sub(r'\{\{(\w+)\|([^}]+)\}\}',lambda m:str(idx[m.group(1)][m.group(2)]),t)
    t=re.sub(r'\{(\w+)\|([^}]+)\}',r,t)
    t=re.sub(r'\[N:(\w+)\]',lambda m:str(lines[m.group(1)]),t)
    t=re.sub(r'\[T:(\w+)\]',lambda m:str(thms[m.group(1)]),t)
    return t
def ln(k,n): return idx[k][n]
tmpl=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'ro_template.md')).read()
out=sub(tmpl)
p=R+'ReadingOrder.md'; s=open(p).read()
a=s.index('## 2. Lean files'); b=s.index('## 3. TLC')
c=s.index('## 5. Main results')
sec2,sec5=out.split('=====SPLIT=====')
s=s[:a]+sec2.strip()+'\n\n'+s[b:c]+sec5.strip()+'\n'
open(p,'w').write(s)
