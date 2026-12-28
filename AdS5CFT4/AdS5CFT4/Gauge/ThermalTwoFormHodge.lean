import AdS5CFT4.Gauge.VaidyaKGGeometry
import AdS5CFT4.Moduli.D3BlackEinstein
import AdS5CFT4.Protected.TwoFormSourceHodge
/-! Genuine Lorentzian EF Hodge rows for the external NS/RR two-form
topological pair on the neutral black D3 metric. Orientation
(v,r,x,y,z), massive signed branch i*d𝓑=m𝓑, 𝓑=B+iC. The radial component
C_{rz} is retained rather than imposing a static Schwarzschild
coordinate through the horizon. The reused ten oriented complement
rows are metric-independent; inverse factors and determinant here
are the actual black-D3 ones. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalTwoForm
open Real Matrix
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Protected.Witten.TwoFormSource (rowPair rowTriple rowSign actual_hodge_rows)
open scoped BigOperators
abbrev Idx:=Fin 5
abbrev Two:=Idx→Idx→ℝ
abbrev Three:=Idx→Idx→Idx→ℝ
def pdir(i:Idx)(F:ℝ→ℝ)(r:ℝ):ℝ:=if i=1 then deriv F r else 0
def e(i j a b:Idx):ℝ:=if a=i ∧ b=j then 1 else if a=j ∧ b=i then -1 else 0
def B(P:ℝ):Two:=fun i j=>P*e 2 3 i j
def rrForm(Q R:ℝ):Two:=fun i j=>Q*e 0 4 i j+R*e 1 4 i j
def curl(F:ℝ→Two)(r:ℝ)(i j k:Idx):ℝ:=
    pdir i (fun t=>F t j k) r-pdir j (fun t=>F t i k) r+pdir k (fun t=>F t i j) r
def drWedge(F:Two)(i j k:Idx):ℝ:=
    (if i=1 then F j k else 0)-(if j=1 then F i k else 0)+(if k=1 then F i j else 0)

theorem actual_dB {P:ℝ→ℝ}{r p:ℝ}(h:HasDerivAt P p r)(i j k:Idx):
    curl (fun t=>B (P t)) r i j k=drWedge (B p) i j k:=by
  have D(a b:Idx):deriv (fun t=>B (P t) a b) r=B p a b:=(h.mul_const _).deriv
  simp [curl,drWedge,pdir,D]
theorem actual_dC {Q R:ℝ→ℝ}{r q s:ℝ}(h:HasDerivAt Q q r)(g:HasDerivAt R s r)
    (i j k:Idx):
    curl (fun t=>rrForm (Q t) (R t)) r i j k=drWedge (rrForm q s) i j k:=by
  have D(a b:Idx):deriv (fun t=>rrForm (Q t) (R t) a b) r=rrForm q s a b:=
      ((h.mul_const _).add (g.mul_const _)).deriv
  simp [curl,drWedge,pdir,D]

def inv(L H r:ℝ):Matrix Idx Idx ℝ:=VaidyaKG.gi L (H^4) r
def measure(L H r:ℝ):ℝ:=sqrt (-(VaidyaKG.g L (H^4) r).det)
theorem actual_inv (L H r:ℝ):inv L H r=
    !![0,1,0,0,0;1,lapse L H r,0,0,0;0,0,L^2/r^2,0,0;0,0,0,L^2/r^2,0;0,0,0,0,L^2/r^2]:=by
  rw [inv,VaidyaKG.actual_gi];rfl
theorem actual_measure {L H r:ℝ}(hl:0<L)(hr:0<r):measure L H r=(r/L)^3:=by
  rw [measure,VaidyaKG.actual_volume hl hr,VaidyaKG.weight];ring

def raised(L H r:ℝ)(F:Three)(i j k:Idx):ℝ:=
  ∑a:Idx,inv L H r i a*(∑b:Idx,inv L H r j b*(∑c:Idx,inv L H r k c*F a b c))
def star(L H r:ℝ)(F:Three)(n:Fin 10):ℝ:=
    measure L H r*(rowSign n:ℝ)*raised L H r F (rowTriple n).1 (rowTriple n).2.1 (rowTriple n).2.2
theorem raiseSingle (L H r:ℝ)(G:Idx→ℝ)(i:Idx):
    ∑a:Idx,inv L H r i a*G a=
      ![G 1,G 0+lapse L H r*G 1,L^2/r^2*G 2,L^2/r^2*G 3,L^2/r^2*G 4] i:=by
  rw [actual_inv]
  fin_cases i <;>norm_num [Fin.sum_univ_succ]

theorem actual_star_B {L H r:ℝ}(hl:0<L)(hr:0<r)(p:ℝ)(n:Fin 10):
    star L H r (drWedge (B p)) n=
      rrForm (-(L/r)*lapse L H r*p) ((L/r)*p) (rowPair n).1 (rowPair n).2:=by
  unfold star raised
  simp_rw [raiseSingle]
  rw [actual_measure hl hr]
  fin_cases n <;>norm_num [rowTriple,rowSign,rowPair,rrForm,drWedge,B,e] <;>
    field_simp [hl.ne',hr.ne'] <;>ring

theorem actual_star_C {L H r:ℝ}(hl:0<L)(hr:0<r)(q s:ℝ)(n:Fin 10):
    star L H r (drWedge (rrForm q s)) n=
      B ((r/L)*q) (rowPair n).1 (rowPair n).2:=by
  unfold star raised
  simp_rw [raiseSingle]
  rw [actual_measure hl hr]
  fin_cases n <;>norm_num [rowTriple,rowSign,rowPair,rrForm,drWedge,B,e] <;>
    field_simp [hl.ne',hr.ne'] <;>ring

def FirstOrder (L H r m:ℝ)(P Q R:ℝ→ℝ):Prop:=
    ∀n:Fin 10,
      star L H r (curl (fun t=>B (P t)) r) n=
        m*rrForm (Q r) (R r) (rowPair n).1 (rowPair n).2 ∧
      -star L H r (curl (fun t=>rrForm (Q t) (R t)) r) n=
        m*B (P r) (rowPair n).1 (rowPair n).2

theorem actual_rows {L H r m:ℝ}(hl:0<L)(hr:0<r)
    {P Q R:ℝ→ℝ}{p q s:ℝ}(hp:HasDerivAt P p r)(hq:HasDerivAt Q q r)(hR:HasDerivAt R s r):
    FirstOrder L H r m P Q R ↔
      (-(L/r)*lapse L H r*p=m*Q r ∧ (L/r)*p=m*R r ∧ -(r/L)*q=m*P r):=by
  have H1:curl (fun t=>B (P t)) r=drWedge (B p):=by
    funext i j k;exact actual_dB hp i j k
  have H2:curl (fun t=>rrForm (Q t) (R t)) r=drWedge (rrForm q s):=by
    funext i j k;exact actual_dC hq hR i j k
  unfold FirstOrder
  simp_rw [H1,H2,actual_star_B hl hr,actual_star_C hl hr]
  constructor
  · intro H
    have A:=(H 3).1
    have D:=(H 6).1
    have E:=(H 7).2
    exact ⟨by simpa [rowPair,rrForm,e] using A,by simpa [rowPair,rrForm,e] using D,
      by simpa [rowPair,B,e] using E⟩
  · rintro ⟨A,D,E⟩ n
    fin_cases n <;>norm_num [rowPair,rrForm,B,e,A,D,E]
    all_goals first | simpa [neg_mul] using A | simpa [neg_mul] using E
#print axioms actual_dB
#print axioms actual_dC
#print axioms actual_star_B
#print axioms actual_star_C
#print axioms actual_rows
end AdS5CFT4.Gauge.ThermalTwoForm
