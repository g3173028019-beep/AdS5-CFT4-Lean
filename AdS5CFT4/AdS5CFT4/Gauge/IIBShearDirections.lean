import AdS5CFT4.Gauge.IIBShearPolarization
/-! # Independent Riemann, Ricci, and traceless sectional directions
The Weyl map uses the *ambient* dimension. The five internal axes have
zero raw variation but acquire a nonzero trace-subtraction response. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open Finset AdS5CFT4.Localization BlackStringCartan BlackStringProduct
open scoped BigOperators
inductive Direction where | normal | P | Q | T | U deriving DecidableEq, Fintype
def code5:I→ℕ | none=>0 | some i=>i.val+1
def code10:Ten→ℕ | .inl i=>code5 i | .inr _=>5
def signAxis (a:ℕ):ℤ:=if a=2 then 1 else if a=3 then -1 else 0
def spatial (a:ℕ):Bool:=2≤a && a<5
def rawC (h:Direction) (i j:ℕ):ℤ:=
  match h with
  | .normal=>if (i=0 ∧ j=1) ∨ (j=0 ∧ i=1) then 1 else 0
  | .P=>if i=0 then signAxis j else if j=0 then signAxis i else 0
  | .Q=>if i=1 then signAxis j else if j=1 then signAxis i else 0
  | .T=>if spatial i && spatial j then signAxis i+signAxis j else 0
  | .U=>if i=0 then signAxis j^2 else if j=0 then signAxis i^2 else
      if spatial i && spatial j then signAxis i*signAxis j else 0
def ricC (h:Direction) (i:ℕ):ℤ:=match h with
  | .normal=>if i≤1 then 1 else 0 | .P|.Q|.T=>signAxis i | .U=>if i=0 then 2 else 0
def traceC:Direction→ℤ | .normal|.U=>2 | _=>0
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def raw (key:ι→ℕ) (h:Direction):Weight ι ℤ:=fun i j=>if i=j then 0 else rawC h (key i) (key j)
def den (d:ℤ):ℤ:=(d-2)*(d-1)
def direction (d:ℤ) (key:ι→ℕ) (h:Direction):Weight ι ℤ:=fun i j=>if i=j then 0 else
  den d*rawC h (key i) (key j)-(d-1)*(ricC h (key i)+ricC h (key j))+traceC h
def Ric (k:Weight ι ℝ) (i:ι):=∑j,k i j
def Sc (k:Weight ι ℝ):=∑i,Ric k i
def weyl (d:ℝ) (k:Weight ι ℝ):Weight ι ℝ:=fun i j=>if i=j then 0 else
  k i j-(Ric k i+Ric k j-Sc k/(d-1))/(d-2)
def realW (w:Weight ι ℤ):Weight ι ℝ:=fun i j=>(w i j:ℝ)
theorem weyl_add (d:ℝ) (k m:Weight ι ℝ):weyl d (k+m)=weyl d k+weyl d m:=by
  funext i j;by_cases h:i=j <;> simp [weyl,Ric,Sc,h,sum_add_distrib] <;> ring
theorem weyl_scale (d a:ℝ) (k:Weight ι ℝ):weyl d (a • k)=a • weyl d k:=by
  funext i j;by_cases h:i=j <;> simp [weyl,Ric,Sc,h,←mul_sum] <;> ring
theorem from_contractions (d:ℤ) (h1:(d:ℝ)≠1) (h2:(d:ℝ)≠2) (key:ι→ℕ) (h:Direction)
    (er:∀i,∑j,raw key h i j=ricC h (key i)) (es:(∑i,ricC h (key i))=traceC h):
    weyl d (realW (raw key h))=((den d:ℝ)⁻¹) • realW (direction d key h):=by
  have R (i:ι):Ric (realW (raw key h)) i=(ricC h (key i):ℝ):=by
    unfold Ric realW;exact_mod_cast er i
  have S:Sc (realW (raw key h))=(traceC h:ℝ):=by unfold Sc;simp_rw [R];exact_mod_cast es
  funext i j;by_cases e:i=j
  · simp [weyl,realW,direction,e]
  · simp [weyl,e,R,S,realW,raw,direction,den];push_cast;field_simp <;> ring
theorem contractions5 : (∀h i,∑j,raw code5 h i j=ricC h (code5 i)) ∧ (∀h,∑i,ricC h (code5 i)=traceC h):=by decide
theorem contractions10 : (∀h i,∑j,raw code10 h i j=ricC h (code10 i)) ∧ (∀h,∑i,ricC h (code10 i)=traceC h):=by decide
theorem projected5 (h):weyl 5 (realW (raw code5 h))=(1/12:ℝ) • realW (direction 5 code5 h):=by
  simpa [den] using from_contractions 5 (by norm_num) (by norm_num) code5 h (contractions5.1 h) (contractions5.2 h)
theorem projected10 (h):weyl 10 (realW (raw code10 h))=(1/72:ℝ) • realW (direction 10 code10 h):=by
  simpa [den] using from_contractions 10 (by norm_num) (by norm_num) code10 h (contractions10.1 h) (contractions10.2 h)
#print axioms projected10
end AdS5CFT4.Gauge.IIBShear
