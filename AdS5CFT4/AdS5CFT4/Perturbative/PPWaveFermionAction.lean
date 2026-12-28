import AdS5CFT4.Perturbative.PenroseFiveForm
import AdS5CFT4.Perturbative.BMNPlaneWave
import AdS5CFT4.Perturbative.PPWaveCliffordPi
/-! # Reconstructed physical quadratic GS plane-wave fermion modes
With μ=1, the light-cone κ-fixed quadratic type-IIB action has two real
eight-component spinors, chiral kinetic operators ∂τ ± √λ′∂σ,
and RR mass matrix Π=Γ¹Γ²Γ³Γ⁴ on the transverse positive chirality space.
The GS quadratic action and κ gauge are physical inputs. The constant RR
mass is tied to the independent D3 five-form limit; we do not derive full GS.
The following chiral Fock realization makes the Π spectrum concrete. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWaveFermion
open Complex Matrix Real MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
def h (p:ℝ) (s:Chiral):Matrix (Fin 2) (Fin 2) ℂ:=
  !![(p:ℂ),I*piSign s;-(I*piSign s),-(p:ℂ)]
def freq (p:ℝ):ℝ:=Real.sqrt (1+p^2)
theorem massShell (p:ℝ):freq p^2=1+p^2:=Real.sq_sqrt (by positivity)
theorem square (p:ℝ) (s:Chiral):h p s*h p s=(freq p:ℂ)^2 • (1:Matrix (Fin 2) (Fin 2) ℂ):=by
  have A:(piSign s:ℂ)^2=1:=by exact_mod_cast piSquare s
  have B:(freq p:ℂ)^2=1+(p:ℂ)^2:=by exact_mod_cast massShell p
  ext i j;fin_cases i <;>fin_cases j <;>simp [h,Matrix.mul_fin_two,Matrix.one_apply] <;>ring_nf <;>
    simp [A,B,Complex.I_sq] <;>ring
def eigenmode (p:ℝ) (s:Chiral) (E:ℝ):Fin 2→ℂ:=![I*piSign s,(E-p:ℝ)]
theorem eigen (p:ℝ) (s:Chiral) (E:ℝ) (H:E^2=1+p^2):
    h p s *ᵥ eigenmode p s E=(E:ℂ) • eigenmode p s E:=by
  have A:(piSign s:ℂ)^2=1:=by exact_mod_cast piSquare s
  have B:(E:ℂ)^2=1+(p:ℂ)^2:=by exact_mod_cast H
  funext i;fin_cases i <;>simp [h,eigenmode,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
    push_cast <;>ring_nf <;>simp [A,B,Complex.I_sq] <;>ring
theorem frequency_pos (p:ℝ):0<freq p:=Real.sqrt_pos.mpr (by positivity)
theorem eigen_nonzero (p:ℝ) (s:Chiral) (E:ℝ):eigenmode p s E≠0:=by
  intro T
  have H:=congrFun T 0
  simp [eigenmode] at H
  have J:piSign s=0:=H
  have K:=piSquare s;rw [J] at K;norm_num at K
theorem independent_modes (p:ℝ) (s:Chiral) {a b:ℂ}
    (H:a • eigenmode p s (freq p)+b • eigenmode p s (-freq p)=0):a=0∧b=0:=by
  have A:=congrFun H 0;have B:=congrFun H 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eigenmode,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Pi.zero_apply] at A B
  have J0:piSign s≠0:=by intro H;have K:=piSquare s;rw [H] at K;norm_num at K
  have J:(I*(piSign s:ℂ))≠0:=mul_ne_zero Complex.I_ne_zero (by exact_mod_cast J0)
  have S:a+b=0:= (mul_eq_zero.mp (show (a+b)*(I*(piSign s:ℂ))=0 by linear_combination A)).resolve_right J
  have F:(freq p:ℂ)≠0:=by exact_mod_cast (frequency_pos p).ne'
  have T:a*(freq p:ℂ)*2=0:=by push_cast at B;linear_combination B+((freq p:ℂ)+(p:ℂ))*S
  have aa:a=0:=(mul_eq_zero.mp ((mul_eq_zero.mp T).resolve_right (by norm_num))).resolve_right F
  exact ⟨aa,by simpa [aa] using S⟩
def oscillation (m E t σ:ℝ):ℂ:=Complex.exp (I*((m*σ-E*t:ℝ):ℂ))
def wave (m p E:ℝ) (s:Chiral) (t σ:ℝ):Fin 2→ℂ:=oscillation m E t σ • eigenmode p s E
theorem osc_t (m E t σ:ℝ):HasDerivAt (fun u=>oscillation m E u σ) (-(I*(E:ℂ))*oscillation m E t σ) t:=by
  have D0:HasDerivAt (fun u:ℝ=>m*σ-E*u) (-E) t:=by simpa using HasDerivAt.const_sub (m*σ) ((hasDerivAt_id' t).const_mul E)
  have D1:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t D0
  simpa [oscillation,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using (D1.const_mul I).cexp
theorem osc_x (m E t σ:ℝ):HasDerivAt (fun u=>oscillation m E t u) (I*(m:ℂ)*oscillation m E t σ) σ:=by
  have D0:HasDerivAt (fun u:ℝ=>m*u-E*t) m σ:=by simpa using ((hasDerivAt_id' σ).const_mul m).sub_const (E*t)
  have D1:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt σ D0
  simpa [oscillation,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using (D1.const_mul I).cexp
theorem wave_eom (m c E t σ:ℝ) (s:Chiral) (H:E^2=1+(c*m)^2):
    HasDerivAt (fun u=>wave m (c*m) E s u σ) ((-I) • (h (c*m) s *ᵥ wave m (c*m) E s t σ)) t:=by
  have J:=((osc_t m E t σ).smul_const (eigenmode (c*m) s E))
  apply J.congr_deriv
  unfold wave;rw [Matrix.mulVec_smul,eigen _ _ _ H,smul_smul,smul_smul]
  congr 1;ring
theorem paired_energy (m:ℕ):
    HasDerivAt (fun g:ℝ=>2*Real.sqrt (1+g*(m:ℝ)^2)) ((m:ℝ)^2) 0:=BMN.stringPair_linear m
end AdS5CFT4.Perturbative.PPWaveFermion
#print axioms AdS5CFT4.Perturbative.PPWaveFermion.wave_eom
#print axioms AdS5CFT4.Perturbative.PPWaveFermion.independent_modes
