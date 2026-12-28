import AdS5CFT4.SUSY.MassiveRestRealGram
/-! Each nonzero diagonal mode of the measured central-charge Gram
is a complex fermion oscillator after a real positive square-root
rescaling. Null directions are discarded only where the actual
gap vanishes. Explicit finite counting of the four possible
charge-sector gaps precedes the exterior Fock realization. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open Finset Real
def active(M:ℝ)(z:Two→ℝ):Finset Mode:=univ.filter (fun r=>0<gap M z r)
abbrev Active(M:ℝ)(z:Two→ℝ):=↥(active M z)
lemma mem_active(M:ℝ)(z:Two→ℝ)(r:Mode):r∈active M z↔0<gap M z r:=by
 unfold active
 rw [Finset.mem_filter]
 simp only [Finset.mem_univ,true_and]
lemma active_pos{M:ℝ}{z:Two→ℝ}(r:Active M z):0<gap M z r:=by
 exact (Finset.mem_filter.mp r.2).2
theorem long_active{M:ℝ}(hM:0<M)(z:Two→ℝ)(hn:∀i,0≤z i)(hz:∀i,z i<M):
 (active M z).card=8:=by
 have E:active M z=univ:=by
  ext ⟨p,s⟩
  rw [mem_active]
  simp only [mem_univ,iff_true,gap]
  cases s <;>simp <;>linarith [hn p.1,hz p.1]
 rw [E]
 decide
theorem half_active{M:ℝ}(hM:0<M)(z:Two→ℝ)(hz:∀i,z i=M):
 (active M z).card=4:=by
 have E:active M z=univ.filter (fun r:Mode=>r.2=true):=by
  ext ⟨p,s⟩
  rw [mem_active,Finset.mem_filter]
  simp only [mem_univ,true_and,gap]
  cases s <;>simp [hz] <;>linarith
 rw [E]
 decide
theorem quarter_active{M:ℝ}(hM:0<M)(z:Two→ℝ)(i:Two)(hn:∀j,0≤z j)
 (he:z i=M)(hs:∀j,j≠i→z j<M):(active M z).card=6:=by
 have E:active M z=univ.filter (fun r:Mode=>r.2=true∨r.1.1≠i):=by
  ext ⟨p,s⟩
  rw [mem_active,Finset.mem_filter]
  simp only [mem_univ,true_and,gap]
  cases s
  · by_cases H:p.1=i
    · simp [H,he]
    · have K:=hs p.1 H
      simp [H]
      linarith
  · have K:=hn p.1
    simp
    linarith
 rw [E]
 fin_cases i <;>decide
variable {A:Type*} [Ring A] [Algebra ℂ A]
def normalScale{M:ℝ}{z:Two→ℝ}(r:Active M z):ℂ:=((Real.sqrt (gap M z r):ℝ):ℂ)⁻¹
def unitMinus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r:Active M z):A:=
 normalScale r • Aminus D r
def unitPlus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r:Active M z):A:=
 normalScale r • Aplus D r
theorem scale_square{M:ℝ}{z:Two→ℝ}(r:Active M z):normalScale r*normalScale r*(gap M z r:ℂ)=1:=by
 have hp:=active_pos r
 have H:Real.sqrt (gap M z r)*Real.sqrt (gap M z r)=gap M z r:=Real.mul_self_sqrt hp.le
 have N:((Real.sqrt (gap M z r):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hp).ne'
 have Hc:((Real.sqrt (gap M z r):ℝ):ℂ)*((Real.sqrt (gap M z r):ℝ):ℂ)=(gap M z r:ℂ):=by exact_mod_cast H
 unfold normalScale
 rw [←Hc]
 field_simp [N]
theorem unit_minus_minus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Active M z):
 anti (unitMinus D r) (unitMinus D t)=0:=by
 rw [unitMinus,unitMinus,anti_smul_left,anti_smul_right,car_minus_minus,smul_zero,smul_zero]
theorem unit_plus_plus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Active M z):
 anti (unitPlus D r) (unitPlus D t)=0:=by
 rw [unitPlus,unitPlus,anti_smul_left,anti_smul_right,car_plus_plus,smul_zero,smul_zero]
theorem unit_car{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Active M z):
 anti (unitMinus D r) (unitPlus D t)=if r=t then 1 else 0:=by
 rw [unitMinus,unitPlus,anti_smul_left,anti_smul_right,car_minus_plus]
 by_cases H:r=t
 · subst t
   simp only [ite_true,smul_smul,←mul_assoc,scale_square,one_smul]
 · have E:(r:Mode)≠(t:Mode):=fun h=>H (Subtype.ext h)
   simp [H,E]
#print axioms long_active
#print axioms half_active
#print axioms quarter_active
#print axioms unit_car
end AdS5CFT4.SUSY.MassiveRest
