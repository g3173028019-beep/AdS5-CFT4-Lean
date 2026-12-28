import AdS5CFT4.Gauge.STURCurrentIRMass
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! The actual kinetic-normalized extremal AdS2 vector mass
matrix has rank one and nonzero eigenvalue TWO, even for
three unequal charges. Show the explicit two-dimensional
massless subspace and the true unique massive eigenline. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentIR
open Real Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUIncoherent (Vec)
open scoped BigOperators

def dotV(Q:Charge)(h:ℝ)(x:Vec):ℝ:=∑i:Fin 3,v Q h i*x i
def matrix(Q:Charge)(h:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>m0 Q h*v Q h i*v Q h j
def action(Q:Charge)(h:ℝ)(x:Vec):Vec:=fun i=>m0 Q h*v Q h i*dotV Q h x

theorem actual_matrix (Q:Charge)(h:ℝ)(x:Vec):
    Matrix.mulVec (matrix Q h) x=action Q h x:=by
  funext i
  unfold matrix action dotV Matrix.mulVec dotProduct
  norm_num [Fin.sum_univ_three]
  ring

theorem vNorm (Q:Charge)(h:ℝ):dotV Q h (v Q h)=∑i:Fin 3,(v Q h i)^2:=by
  unfold dotV
  apply Finset.sum_congr rfl;intro i _;ring

theorem parallel_eigen {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    action Q h (v Q h)=2 • v Q h:=by
  have E:=actual_nonzero_eigenvalue hp qp ext
  funext i
  unfold action
  rw [vNorm]
  simp only [Pi.smul_apply,nsmul_eq_mul]
  linear_combination (v Q h i)*E

theorem orthogonal_zero (Q:Charge)(h:ℝ)(x:Vec)(orth:dotV Q h x=0):
    action Q h x=0:=by
  funext i;unfold action;rw [orth,mul_zero];rfl

theorem vNorm_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    0<dotV Q h (v Q h):=by
  have E:=actual_nonzero_eigenvalue hp qp ext
  have M:=m0_positive hp qp
  rw [vNorm]
  by_contra N
  have Z:=mul_nonpos_of_nonneg_of_nonpos M.le (le_of_not_gt N)
  rw [E] at Z
  norm_num at Z

def dotMap (Q:Charge)(h:ℝ):Vec→ₗ[ℝ] ℝ where
  toFun:=dotV Q h
  map_add':=by intro a b;unfold dotV;simp [Pi.add_apply,Fin.sum_univ_three];ring
  map_smul':=by intro r a;unfold dotV;simp [Pi.smul_apply,Fin.sum_univ_three,smul_eq_mul];ring

theorem dot_surjective {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    Function.Surjective (dotMap Q h):=by
  intro a
  let n:=dotV Q h (v Q h)
  have np:0<n:=vNorm_positive hp qp ext
  refine ⟨fun i=>a/n*v Q h i,?_⟩
  change dotV Q h (fun i=>a/n*v Q h i)=a
  calc
    _=a/n*n:=by unfold n dotV;norm_num [Fin.sum_univ_three];ring
    _=_:=by field_simp [np.ne']

theorem massless_dimension {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    Module.finrank ℝ (dotMap Q h).ker=2:=by
  have H:=(dotMap Q h).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (dot_surjective hp qp ext),finrank_top,Module.finrank_self] at H
  norm_num [Vec,Module.finrank_fintype_fun_eq_card] at H
  omega

theorem kernel_iff {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h)(x:Vec):
    action Q h x=0 ↔ dotV Q h x=0:=by
  constructor
  · intro H
    have N:=vNorm_positive hp qp ext
    by_contra C
    have Z(i:Fin 3):v Q h i=0:=by
      have E:=congrArg (fun a:Vec=>a i) H
      change m0 Q h*v Q h i*dotV Q h x=0 at E
      exact (mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_right C)).resolve_left (m0_positive hp qp).ne'
    unfold dotV at N
    simp [Z] at N
  · exact orthogonal_zero Q h x

def parallelPart (Q:Charge)(h:ℝ)(x:Vec):Vec:=fun i=>dotV Q h x/dotV Q h (v Q h)*v Q h i

theorem orthogonal_decomposition {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h)(x:Vec):
    action Q h (parallelPart Q h x)=2 • parallelPart Q h x ∧
      action Q h (x-parallelPart Q h x)=0:=by
  have N:dotV Q h (v Q h)≠0:=(vNorm_positive hp qp ext).ne'
  have H:=actual_nonzero_eigenvalue hp qp ext
  rw [←vNorm] at H
  have P:dotV Q h (parallelPart Q h x)=dotV Q h x:=by
    calc
      _=dotV Q h x/dotV Q h (v Q h)*dotV Q h (v Q h):=by
        change (∑i:Fin 3,v Q h i*(dotV Q h x/dotV Q h (v Q h)*v Q h i))=
          dotV Q h x/dotV Q h (v Q h)*(∑i:Fin 3,v Q h i*v Q h i)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl;intro i _;ring
      _=_:=by field_simp [N]
  constructor
  · funext i
    unfold action
    rw [P]
    have E: m0 Q h=2/dotV Q h (v Q h):=(eq_div_iff N).mpr H
    rw [E]
    simp only [Pi.smul_apply,nsmul_eq_mul]
    unfold parallelPart
    ring
  · apply orthogonal_zero
    have A:dotV Q h (x-parallelPart Q h x)=dotV Q h x-dotV Q h (parallelPart Q h x):=by
      unfold dotV
      simp [Pi.sub_apply,Fin.sum_univ_three];ring
    rw [A,P,sub_self]

theorem physical_dimensions {ell Δ:ℝ}(hell:ell=0∨ell=2)(hd:1≤Δ)
    (mass:Δ*(Δ-1)=ell): (ell=0 ∧ Δ=1) ∨ (ell=2 ∧ Δ=2):=by
  rcases hell with rfl|rfl
  · left;refine ⟨rfl,?_⟩
    have H:Δ≠0:=by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp mass).resolve_left H)
  · right;refine ⟨rfl,?_⟩
    have H:(Δ-2)*(Δ+1)=0:=by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (by linarith))

#print axioms parallel_eigen
#print axioms massless_dimension
#print axioms kernel_iff
#print axioms orthogonal_decomposition
end AdS5CFT4.Gauge.STURCurrentIR
