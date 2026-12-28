import AdS5CFT4.Localization.DInstantonProduct
/-! # The first two internal modes are genuine SO(6) harmonics
Use rotation vector fields on ℝ⁶, tangent to its unit sphere. Squaring a
generator differentiates its position-dependent coefficients as well; it
is not a fixed-direction Hessian. The trace and eigenvalues follow before
one inserts the KK mass/dimension dictionary. -/
open Real Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonCasimir
open AdS5CFT4.Moduli DInstantonProduct
def vector (i j:Fin 6) (x:D3Transverse):D3Transverse:=WithLp.toLp 2 (fun k ↦
  (if k=j then x i else 0)-(if k=i then x j else 0))
def rotD (i j:Fin 6) (F:D3Transverse→ℝ) (x:D3Transverse):=deriv (fun t:ℝ ↦F (x+t • vector i j x)) 0
def casimir (F:D3Transverse→ℝ) (x:D3Transverse):=(1/2:ℝ)*∑i:Fin 6,∑j:Fin 6,rotD i j (rotD i j F) x
def Y₁ (v x:D3Transverse):=transverseDot x v
def Y₂ (v x:D3Transverse):=Y₁ v x^2-transverseSq x*transverseSq v/6
def B (v:D3Transverse) (i j:Fin 6) (x:D3Transverse):=x i*v j-x j*v i
def T (v:D3Transverse) (i j:Fin 6) (x:D3Transverse):=if i=j then 0 else -(x i*v i+x j*v j)
private theorem pairing (v u x:D3Transverse) (t:ℝ):
    Y₁ v (x+t •u)=Y₁ v x+t*Y₁ v u := by
  simp only [Y₁,transverseDot,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    mul_assoc,←Finset.mul_sum]
private theorem lin (a b:ℝ):HasDerivAt (fun t:ℝ ↦a+t*b) b 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)
private theorem tangent_value (x v:D3Transverse) (i j:Fin 6):Y₁ v (vector i j x)=B v i j x := by
  simp [Y₁,vector,transverseDot,PiLp.toLp_apply,sub_mul,ite_mul,Finset.sum_sub_distrib,B]
theorem tangent (x:D3Transverse) (i j:Fin 6):transverseDot x (vector i j x)=0 := by
  rw [show transverseDot x (vector i j x)=Y₁ x (vector i j x) by simp [Y₁,transverseDot,mul_comm],tangent_value];unfold B;ring
private theorem LD (v x:D3Transverse) (i j:Fin 6):
    HasDerivAt (fun t:ℝ ↦Y₁ v (x+t •vector i j x)) (B v i j x) 0 := by
  simp_rw [pairing,tangent_value];apply lin
private theorem BD (v x:D3Transverse) (i j:Fin 6):
    HasDerivAt (fun t:ℝ ↦B v i j (x+t •vector i j x)) (T v i j x) 0 := by
  have E (t:ℝ):B v i j (x+t •vector i j x)=B v i j x+t*T v i j x := by
    by_cases h:i=j
    · subst j;simp [B,T]
    · simp [B,T,h,Ne.symm h,vector,PiLp.toLp_apply,PiLp.add_apply,PiLp.smul_apply];ring
  simp_rw [E];apply lin
theorem first (v x:D3Transverse) (i j:Fin 6):rotD i j (Y₁ v) x=B v i j x := (LD v x i j).deriv
theorem second (v x:D3Transverse) (i j:Fin 6):rotD i j (Y₂ v) x=2*Y₁ v x*B v i j x := by
  have ds:=sq_directional x (vector i j x)
  rw [tangent,mul_zero] at ds
  have D:=((LD v x i j).pow 2).sub ((ds.mul_const (transverseSq v)).div_const 6)
  unfold rotD Y₂
  convert D.deriv using 1 <;>simp [Pi.pow_apply] <;>ring
private theorem sumT (v x:D3Transverse):(∑i:Fin 6,∑j:Fin 6,T v i j x)= -10*Y₁ v x := by
  simp [T,Y₁,transverseDot,Fin.sum_univ_six];ring
private theorem squares (v x:D3Transverse):(∑i:Fin 6,∑j:Fin 6,(B v i j x)^2)=2*(transverseSq x*transverseSq v-Y₁ v x^2) := by
  simp only [B,transverseSq,Y₁,transverseDot,Fin.sum_univ_six];ring
theorem eigen₁ (v x:D3Transverse):casimir (Y₁ v) x= -5*Y₁ v x := by
  have D (i j:Fin 6):rotD i j (rotD i j (Y₁ v)) x=T v i j x := by
    change deriv (fun t ↦rotD i j (Y₁ v) (x+t •vector i j x)) 0=_
    simp_rw [first];exact (BD v x i j).deriv
  simp_rw [casimir,D,sumT];ring
theorem eigen₂ (v x:D3Transverse):casimir (Y₂ v) x= -12*Y₂ v x := by
  have D (i j:Fin 6):rotD i j (rotD i j (Y₂ v)) x=2*(B v i j x)^2+(2*Y₁ v x)*T v i j x := by
    change deriv (fun t ↦rotD i j (Y₂ v) (x+t •vector i j x)) 0=_
    simp_rw [second]
    have H:=((LD v x i j).const_mul 2).mul (BD v x i j)
    erw [H.deriv];simp;ring
  simp_rw [casimir,D,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [squares,sumT];unfold Y₂;ring
#print axioms eigen₁
#print axioms eigen₂
end AdS5CFT4.Localization.DInstantonCasimir

