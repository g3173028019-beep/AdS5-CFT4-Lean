import AdS5CFT4.Gauge.SO6CriticalSpectrum
import AdS5CFT4.Gauge.SO6TraceTangent
import Mathlib.Analysis.Matrix.PosDef
/-! The actual potential jet on the positive unimodular scalar slice,
its full symmetric tangent condition and the exact equivalence to a
positive matrix spectral equation. No assumed common eigenbasis or
ansatz. Uses the general real symmetric spectral theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix Unitary
open scoped BigOperators
def potentialGradient(T:Mat):Mat:=(2:ℝ)•T-T.trace•(1:Mat)
def shapePolynomial(T:Mat):Mat:=(2:ℝ)•(T*T)-T.trace•T
def shapeStationary(T:Mat):Prop:=∃c:ℝ,shapePolynomial T=c•(1:Mat)
def potentialStationary(T:Mat):Prop:=
  ∀H:Mat,Hᵀ=H→(T⁻¹*H).trace=0→(H*potentialGradient T).trace=0

theorem multiply_gradient(T:Mat):T*potentialGradient T=shapePolynomial T:=by
  simp [potentialGradient,shapePolynomial,Matrix.mul_sub,Matrix.mul_smul]
theorem gradient_symmetric {T:Mat}(ht:Tᵀ=T):(potentialGradient T)ᵀ=potentialGradient T:=by
  simp [potentialGradient,Matrix.transpose_sub,Matrix.transpose_smul,ht]

theorem actual_stationary_shape {T:Mat}(hn:T.det≠0)(ht:Tᵀ=T):
    potentialStationary T↔shapeStationary T:=by
  constructor
  · intro S
    have E:potentialGradient T=((T*potentialGradient T).trace/6)•T⁻¹:=
      (sym_tangent_complement hn ht (gradient_symmetric ht)).mp S
    refine ⟨(T*potentialGradient T).trace/6,?_⟩
    rw [←multiply_gradient]
    conv_lhs=>rw [E]
    rw [Matrix.mul_smul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)]
  · rintro ⟨c,C⟩ H hH htr
    rw [←multiply_gradient] at C
    have E:=congrArg (fun X:Mat=>T⁻¹*X) C
    change T⁻¹*(T*potentialGradient T)=T⁻¹*(c•(1:Mat)) at E
    rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
      one_mul,Matrix.mul_smul,mul_one] at E
    rw [E,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_mul_comm H T⁻¹,htr,smul_zero]

theorem physical_potential_stationary {g:ℝ}(hg:g≠0)(T:Mat):
    (∀H:Mat,Hᵀ=H→(T⁻¹*H).trace=0→deriv (fun t:ℝ=>potential g (T+t•H)) 0=0)↔
      potentialStationary T:=by
  have J(H:Mat):deriv (fun t:ℝ=>potential g (T+t•H)) 0=
    g^2*(H*potentialGradient T).trace:=by
    have D:=(true_potential_variation g (affineJet T H 0)).deriv
    simpa [potentialGradient,zero_smul,add_zero] using D
  unfold potentialStationary
  simp_rw [J,mul_eq_zero,pow_ne_zero _ hg,false_or]

def eigenSix {T:Mat}(h:T.IsHermitian):EigenSix:=h.eigenvalues
theorem conjugated_shape {T:Mat}(h:T.IsHermitian):
    conjStarAlgAut ℝ _ (star h.eigenvectorUnitary) (shapePolynomial T)=
      diagonal (fun i=>2*(eigenSix h i)^2-spectralSum (eigenSix h)*eigenSix h i):=by
  have D:conjStarAlgAut ℝ _ (star h.eigenvectorUnitary) T=diagonal (eigenSix h):=by
    simpa [eigenSix] using h.conjStarAlgAut_star_eigenvectorUnitary
  have tr:T.trace=spectralSum (eigenSix h):=by
    simpa [spectralSum,eigenSix] using h.trace_eq_sum_eigenvalues
  unfold shapePolynomial
  rw [map_sub,map_smul,map_mul,D,map_smul,D,tr,diagonal_mul_diagonal,
    ←diagonal_smul,←diagonal_smul,←diagonal_sub]
  have E:((2:ℝ)•(fun i:Fin 6=>eigenSix h i*eigenSix h i))=(fun i=>2*(eigenSix h i)^2):=by
    funext i
    change 2*(eigenSix h i*eigenSix h i)=2*(eigenSix h i)^2
    ring
  rw [E]
  rfl

theorem actual_matrix_spectral_iff {T:Mat}(h:T.IsHermitian):
    shapeStationary T↔spectralEquation (eigenSix h):=by
  constructor
  · rintro ⟨c,C⟩
    have E:=congrArg (fun X:Mat=>conjStarAlgAut ℝ _ (star h.eigenvectorUnitary) X) C
    rw [conjugated_shape h,map_smul,map_one] at E
    refine ⟨c,?_⟩
    intro i
    have K:=congrArg (fun X:Mat=>X i i) E
    simpa [Matrix.smul_apply] using K
  · rintro ⟨c,C⟩
    refine ⟨c,?_⟩
    apply (conjStarAlgAut ℝ _ (star h.eigenvectorUnitary)).injective
    change conjStarAlgAut ℝ _ (star h.eigenvectorUnitary) (shapePolynomial T)=
      conjStarAlgAut ℝ _ (star h.eigenvectorUnitary) (c•(1:Mat))
    rw [conjugated_shape h,map_smul,map_one]
    ext i j
    by_cases e:i=j
    · subst j;simpa [Matrix.smul_apply] using C i
    · simp [Matrix.diagonal_apply_ne _ e,Matrix.smul_apply,Matrix.one_apply_ne e]

theorem actual_matrix_critical_spectrum {T:Mat}(h:T.PosDef)(det:T.det=1)
    (stat:potentialStationary T):
    eigenSix h.1=(fun _=>1)∨∃i:Fin 6,∃b:ℝ,0<b∧3*b^6=1∧
      eigenSix h.1=(fun k=>if k=i then 3*b else b):=by
  have sym:Tᵀ=T:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.1.eq
  have hn:T.det≠0:=by rw [det];norm_num
  have sp:spectralEquation (eigenSix h.1):=
    (actual_matrix_spectral_iff h.1).mp ((actual_stationary_shape hn sym).mp stat)
  have dt:∏i:Fin 6,eigenSix h.1 i=1:=by
    have E:=h.1.det_eq_prod_eigenvalues
    rw [det] at E
    simpa [eigenSix] using E.symm
  exact actual_critical_spectra (eigenSix h.1) (fun i=>h.eigenvalues_pos i) dt sp
#print axioms actual_stationary_shape
#print axioms physical_potential_stationary
#print axioms actual_matrix_spectral_iff
#print axioms actual_matrix_critical_spectrum
end AdS5CFT4.Gauge.SO6
