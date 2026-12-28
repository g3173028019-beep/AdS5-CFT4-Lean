import Mathlib
/-! Leading weak NR Coulomb equation, not a full planar scattering equation.
The Fourier normalization is the usual Coulomb -4πκ/|k|² and d³q/(2π)^3.
The round S³ chart Jacobian (2a/D)^3 and Funk–Hecke formula are classical geometric inputs. The singular angular integral and complete transformed integrand are checked here. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombOniumFock
open Real Set MeasureTheory
open scoped Interval InnerProductSpace

def reg : ℕ → ℝ → ℝ
| 0, _ => 0
| n+1, t => reg n t+cos ((n:ℝ)*t)+cos (((n+1:ℕ):ℝ)*t)
lemma reg_cont (n:ℕ) : Continuous (reg n) := by
 induction n with
 | zero => exact continuous_const
 | succ n ih =>
   change Continuous (fun t:ℝ=>reg n t+cos ((n:ℝ)*t)+cos (((n+1:ℕ):ℝ)*t))
   exact (ih.add (by fun_prop)).add (by fun_prop)
lemma reg_actual (n:ℕ)(t:ℝ) : (1-cos t)*reg n t=sin ((n:ℝ)*t)*sin t := by
 induction n with
 | zero => simp [reg]
 | succ n ih =>
   change (1-cos t)*(reg n t+cos ((n:ℝ)*t)+cos (((n+1:ℕ):ℝ)*t))=sin (((n+1:ℕ):ℝ)*t)*sin t
   push_cast
   rw [show ((n:ℝ)+1)*t=(n:ℝ)*t+t by ring,cos_add,sin_add]
   linear_combination ih - cos ((n:ℝ)*t)*Real.sin_sq_add_cos_sq t
lemma cos_cont (n:ℕ):Continuous (fun t:ℝ=>cos ((n:ℝ)*t)):=by fun_prop
lemma integral_cos_nat {n:ℕ}(np:0<n): (∫ t in 0..π,cos ((n:ℝ)*t))=0 := by
 have nn:(n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt np)
 have J (t:ℝ):HasDerivAt (fun x:ℝ=>sin ((n:ℝ)*x)/(n:ℝ)) (cos ((n:ℝ)*t)) t:=by
  have A:=(((hasDerivAt_id t).const_mul (n:ℝ)).sin).div_const (n:ℝ)
  apply A.congr_deriv
  simp [nn,mul_comm,mul_div_cancel_right₀]
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>J t) ((cos_cont n).intervalIntegrable _ _)]
 simp [Real.sin_nat_mul_pi]
lemma integral_reg_step (n:ℕ) :
 (∫ t in 0..π,reg (n+1) t)=(∫ t in 0..π,reg n t)+(∫ t in 0..π,cos ((n:ℝ)*t))+(∫ t in 0..π,cos (((n+1:ℕ):ℝ)*t)):=by
 change (∫ t in 0..π,reg n t+cos ((n:ℝ)*t)+cos (((n+1:ℕ):ℝ)*t))=_
 have A:=intervalIntegral.integral_add (μ:=volume) (a:=0) (b:=π) (((reg_cont n).add (cos_cont n)).intervalIntegrable _ _) ((cos_cont (n+1)).intervalIntegrable _ _)
 have B:=intervalIntegral.integral_add (μ:=volume) (a:=0) (b:=π) ((reg_cont n).intervalIntegrable _ _) ((cos_cont n).intervalIntegrable _ _)
 have A':(∫ t in 0..π,reg n t+cos ((n:ℝ)*t)+cos (((n+1:ℕ):ℝ)*t))=(∫ t in 0..π,reg n t+cos ((n:ℝ)*t))+(∫ t in 0..π,cos (((n+1:ℕ):ℝ)*t)):=A
 have B':(∫ t in 0..π,reg n t+cos ((n:ℝ)*t))=(∫ t in 0..π,reg n t)+(∫ t in 0..π,cos ((n:ℝ)*t)):=B
 rw [A',B']
lemma integral_reg_succ (n:ℕ) : (∫ t in 0..π,reg (n+1) t)=π := by
 induction n with
 | zero =>
   rw [integral_reg_step,integral_cos_nat (n:=1) (by decide)]
   simp [reg]
 | succ n ih =>
   rw [integral_reg_step,ih,integral_cos_nat (n:=n+1) (by omega),integral_cos_nat (n:=n+1+1) (by omega)]
   simp

def angular (n:ℕ)(t:ℝ):ℝ:=4*π*(sin ((n:ℝ)*t)/((n:ℝ)*sin t))*sin t^2/(2*(1-cos t))
lemma angular_eq {n:ℕ}(np:0<n) {t:ℝ}(ht:t∈Ioo 0 π):
 angular n t=(2*π/(n:ℝ))*reg n t:=by
 have nn:(n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt np)
 have sn:(sin t)≠0:=(Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
 have cn:1-cos t≠0:=by
  have H:=Real.cos_lt_cos_of_nonneg_of_le_pi (x:=0) (y:=t) le_rfl ht.2.le ht.1
  rw [Real.cos_zero] at H
  linarith
 calc
  angular n t=(2*π/(n:ℝ))*(sin ((n:ℝ)*t)*sin t/(1-cos t)):=by unfold angular;field_simp [nn,sn,cn] <;> ring
  _=_:=by rw [←reg_actual n t];field_simp [nn,cn] <;>ring

def sphereEigen (n:ℕ):ℝ:=∫ t in 0..π,angular n t
theorem actual_sphereEigen {n:ℕ}(np:0<n) : IntervalIntegrable (angular n) volume 0 π ∧ sphereEigen n=2*π^2/(n:ℝ):=by
 have E:EqOn (angular n) (fun t=>2*π/(n:ℝ)*reg n t) (Ioo 0 π):=fun _ ht=>angular_eq np ht
 have H:Continuous (fun t=>2*π/(n:ℝ)*reg n t):=(reg_cont n).const_mul _
 refine ⟨(intervalIntegrable_congr_uIoo (by simpa [uIoo_of_le Real.pi_pos.le] using E)).mpr (H.intervalIntegrable _ _),?_⟩
 unfold sphereEigen
 rw [intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le E,intervalIntegral.integral_const_mul]
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt np)
 rw [integral_reg_succ]
 ring

abbrev P:=EuclideanSpace ℝ (Fin 3)
def den (a:ℝ)(p:P):ℝ:=a^2+‖p‖^2
lemma den_pos {a:ℝ}(ap:0<a)(p:P):0<den a p:=by unfold den;positivity
def s0 (a:ℝ)(p:P):ℝ:=(‖p‖^2-a^2)/den a p
def sv (a:ℝ)(p:P):P:=(2*a/den a p) • p
def chord (a:ℝ)(p q:P):ℝ:=(s0 a p-s0 a q)^2+‖sv a p-sv a q‖^2
theorem actual_unit {a:ℝ}(ap:0<a)(p:P):s0 a p^2+‖sv a p‖^2=1:=by
 unfold s0 sv
 rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
 field_simp [(den_pos ap p).ne']
 unfold den;ring
theorem actual_chord {a:ℝ}(ap:0<a)(p q:P):chord a p q=4*a^2*‖p-q‖^2/(den a p*den a q):=by
 unfold chord s0 sv
 rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul]
 simp only [Real.norm_eq_abs,mul_pow,sq_abs]
 field_simp [(den_pos ap p).ne',(den_pos ap q).ne']
 unfold den;ring

def jac (a:ℝ)(q:P):ℝ:=(2*a/den a q)^3
def wave (a:ℝ)(ψ:P→ℝ)(q:P):ℝ:=ψ q/(den a q)^2
def chartOp (a:ℝ)(ψ:P→ℝ)(p:P):ℝ:=∫ q, jac a q*ψ q/chord a p q
def momentumOp (a:ℝ)(ψ:P→ℝ)(p:P):ℝ:=∫ q, wave a ψ q/‖p-q‖^2
lemma actual_kernel {a:ℝ}(ap:0<a)(ψ:P→ℝ)(p q:P):
 jac a q*ψ q/chord a p q=(2*a*den a p)*(wave a ψ q/‖p-q‖^2):=by
 rw [actual_chord ap]
 by_cases h:p=q
 · subst q;simp
 have N:‖p-q‖≠0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
 unfold jac wave
 field_simp [ap.ne',(den_pos ap p).ne',(den_pos ap q).ne',N]
 <;>ring
theorem actual_operators {a:ℝ}(ap:0<a)(ψ:P→ℝ)(p:P):
 chartOp a ψ p=(2*a*den a p)*momentumOp a ψ p:=by
 unfold chartOp momentumOp
 simp_rw [actual_kernel ap ψ p,integral_const_mul]
theorem actual_Schr {a:ℝ}(ap:0<a)(μ κ:ℝ)(ψ:P→ℝ)(p:P):
 den a p*wave a ψ p=(μ*κ/π^2)*momentumOp a ψ p ↔
 ψ p=(μ*κ/(2*a*π^2))*chartOp a ψ p:=by
 have D:den a p≠0:=(den_pos ap p).ne'
 have F:den a p*wave a ψ p=ψ p/den a p:=by unfold wave;field_simp [D]
 have G:(μ*κ/(2*a*π^2))*((2*a*den a p)*momentumOp a ψ p)=((μ*κ/π^2)*momentumOp a ψ p)*den a p:=by
  field_simp [ap.ne',Real.pi_ne_zero] <;> ring
 rw [F,actual_operators ap,G,div_eq_iff D]
/-- `eig` = standard Funk–Hecke on the round S³ for the actual angular harmonic of degree n−1, pulled back by the stereographic chart. Its coefficient is measured above rather than assumed numerically. -/
theorem actual_quantization {a:ℝ}(ap:0<a)(μ κ:ℝ){n:ℕ}(np:0<n)(ψ:P→ℝ)(nz:∃p,ψ p≠0)
 (eig:∀p,chartOp a ψ p=sphereEigen n*ψ p):
 (∀p,den a p*wave a ψ p=(μ*κ/π^2)*momentumOp a ψ p) ↔ a*(n:ℝ)=μ*κ:=by
 have nn:(n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt np)
 have an:a*(n:ℝ)≠0:=mul_ne_zero ap.ne' nn
 have F:(μ*κ/(2*a*π^2))*(2*π^2/(n:ℝ))=μ*κ/(a*(n:ℝ)):=by
  field_simp [ap.ne',Real.pi_ne_zero,nn] <;> ring
 constructor
 · intro H
   obtain ⟨p,hp⟩:=nz
   have J:=(actual_Schr ap μ κ ψ p).mp (H p)
   rw [eig,(actual_sphereEigen np).2,←mul_assoc,F] at J
   have G:1=μ*κ/(a*(n:ℝ)):=mul_right_cancel₀ hp (by simpa using J)
   have E:=(eq_div_iff an).mp G
   simpa using E
 · intro H p
   apply (actual_Schr ap μ κ ψ p).mpr
   rw [eig,(actual_sphereEigen np).2,←mul_assoc,F,←H,div_self an,one_mul]
theorem actual_energy {μ a:ℝ}(mp:0<μ)(κ:ℝ){n:ℕ}(np:0<n)(H:a*(n:ℝ)=μ*κ):
 -(a^2)/(2*μ)=-(μ*κ^2)/(2*(n:ℝ)^2):=by
 have nn:(n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt np)
 have E:a=μ*κ/(n:ℝ):=(eq_div_iff nn).mpr H
 rw [E];field_simp [mp.ne',nn] <;> ring
#print axioms actual_sphereEigen
#print axioms actual_unit
#print axioms actual_chord
#print axioms actual_operators
#print axioms actual_quantization
#print axioms actual_energy
end AdS5CFT4.Moduli.CoulombOniumFock
