import AdS5CFT4.Gauge.VectorShearKillingForm
import AdS5CFT4.Gauge.MagneticHotGeometry
/-! # Both real magnetic shear polarizations in a single five-dimensional metric
A time/radial dependent shape is inserted in the actual metric,
q²(dy+H dx)². y is either parallel or transverse to B. The inverse is
verified before using it to raise the true Killing two-form or Maxwell field. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open VectorKomar
open scoped Matrix
abbrev I:=Fin 4 -- (time,proper radial,shear direction x,spectator)
abbrev J:=Option I -- none = translational Killing fibre y
def basisV (v:ℝ) (i:I):ℝ:=if i=2 then v else 0
def low (n w p:ℝ):I→ℝ:= ![-n^2,1,w^2,p^2]
def baseInv (n w p:ℝ) (i j:I):=if i=j then (low n w p i)⁻¹ else 0
def baseLow (n w p:ℝ) (i j:I):=if i=j then low n w p i else 0
def metric (n w p q H:ℝ) (i j:J):ℝ:=prTwo (baseLow n w p) i j+q^2*θ (basisV H) i*θ (basisV H) j
def inverse (n w p q H:ℝ) (a b:J):ℝ:=match a,b with
  | none, none =>1/q^2+H^2/w^2
  | none, some j => if j=2 then -H/w^2 else 0
  | some j, none => if j=2 then -H/w^2 else 0
  | some i, some j =>baseInv n w p i j
theorem raise_lower {n w p q:ℝ} (hn:0<n) (hw:0<w) (hp:0<p) (hq:0<q) (H:ℝ) (i j:J):
    (∑k:J,inverse n w p q H i k*metric n w p q H k j)=if i=j then 1 else 0:=by
  rcases i with _|i <;> rcases j with _|j
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [Fintype.sum_option,Fin.sum_univ_four,metric,inverse,prTwo,basisV,θ,baseInv,baseLow,low] <;>
    field_simp [hn.ne',hw.ne',hp.ne',hq.ne'] <;>ring

def density (n w p q:ℝ):=n*w*p*q
def curlH (v r:ℝ):Metric I:= ![![0,0,v,0],![0,0,r,0],![-v,-r,0,0],![0,0,0,0]]
def dQ (q q1:ℝ):I→ℝ:= ![0,2*q*q1,0,0]
def current (n w p q H q1 v r:ℝ) (i j:I):=
  density n w p q*ssum (fun a=>hrow (baseInv n w p) (basisV H) i a*
    ssum (fun b=>hrow (baseInv n w p) (basisV H) j b*dK (q^2) (dQ q q1) (basisV H) (curlH v r) a b))
theorem real_rows {n w:ℝ} (hn:0<n) (hw:0<w) (p q H q1 v r:ℝ):
    current n w p q H q1 v r 1 2=n*(q^3*p/w)*r ∧
    current n w p q H q1 v r 0 2= -(q^3*p/w)/n*v:=by
  unfold current;rw [horizontal_Komar,horizontal_Komar]
  constructor <;>norm_num [density,baseInv,low,Fin.sum_univ_four,curlH] <;>
    field_simp [hn.ne',hw.ne'] <;>ring

inductive Channel | parallel | transverse deriving DecidableEq
open Channel
/-- Static magnetic two-form. In the parallel case it has no fibre leg;
in the transverse case it is the area form of the whole sheared two-plane. -/
def field (c:Channel) (B:ℝ) (i j:J):ℝ:=
  let y:J:=if c=parallel then some 3 else none
  if i=some 2 ∧ j=y then B else if j=some 2 ∧ i=y then -B else 0
def Fup (c:Channel) (B n w p q H:ℝ) (i j:J):=
  ∑a:J,inverse n w p q H i a*∑b:J,inverse n w p q H j b*field c B a b
theorem magnetic_shear_force (c:Channel) (B n w p q H:ℝ):
    (∑j:J,Fup c B n w p q H (some 2) j*field c B none j)=0 ∧
    (∀j:J,Fup c B n w p q H (some 0) j=0 ∧ Fup c B n w p q H (some 1) j=0):=by
  cases c <;>constructor
  all_goals try intro j; rcases j with _|j
  all_goals try fin_cases j
  all_goals norm_num [Fup,field,inverse,baseInv,low,Fintype.sum_option,Fin.sum_univ_four] <;>ring <;>simp
#print axioms raise_lower
#print axioms real_rows
#print axioms magnetic_shear_force
end AdS5CFT4.Gauge.MagneticShear
