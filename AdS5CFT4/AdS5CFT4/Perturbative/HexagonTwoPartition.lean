import AdS5CFT4.Perturbative.HexagonPhysicalPair

/-! Exact finite two-excitation bipartition Pfaffian-free sum
of Eq.(33), App.I of arXiv:1505.06745. Real rapidity reflection
makes the squared partition factor divided by the physical
scattering phase a genuine positive norm. The full finite-g
Gaudin determinant and on-shell quantization are separate inputs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hexagon
open Complex
open scoped ComplexConjugate

def piece (g u v : ℝ) (l : ℕ) (b c : Bool) : ℂ :=
  (if b then -(marker g u)^l else 1)*
  (if c then -(marker g v)^l else 1)*
  (if !b && c then f g u v else if b && !c then f g v u else 1)

def partition (g u v : ℝ) (l : ℕ) :=
  h g u v*∑ b:Bool, ∑ c:Bool,piece g u v l b c

theorem partition_exact (g u v : ℝ) (l : ℕ) (G : 0<g) (N : u≠v) :
    partition g u v l=h g u v*(1+marker g u^l*marker g v^l)-
      marker g v^l-scatter g u v*marker g u^l := by
  unfold partition piece f scatter
  simp only [Fintype.sum_bool,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,if_false,if_true,mul_one,one_mul]
  field_simp [h_ne g u v G N,h_ne g v u G N.symm] <;>ring

theorem partition_cyclic (g u : ℝ) (l : ℕ) (G : 0<g) (U : u≠0) :
    partition g u (-u) l=2*h g u (-u)-conj (marker g u^l)-scatter g u (-u)*marker g u^l := by
  have N:u≠-u:=by intro E;apply U;linarith
  rw [partition_exact g u (-u) l G N,←mul_pow,marker_cyclic g u G,one_pow,marker_reflect g u G]
  rw [map_pow]
  ring

private theorem conjugate_aux (a z : ℂ) (H : a≠0) :
    2*a-conj z-(a/conj a)*z=(a/conj a)*conj (2*a-conj z-(a/conj a)*z) := by
  have K : conj a≠0:=by simpa using H
  simp only [map_sub,map_mul,map_ofNat,map_div₀,starRingEnd_apply,star_star]
  field_simp [H,K] <;>ring

theorem partition_conjugate (g u : ℝ) (l : ℕ) (G : 0<g) (U : u≠0) :
    partition g u (-u) l= scatter g u (-u)*conj (partition g u (-u) l) := by
  have N:u≠-u:=by intro E;apply U;linarith
  have H:=h_ne g u (-u) G N
  rw [partition_cyclic g u l G U]
  have S:scatter g u (-u)=h g u (-u)/conj (h g u (-u)):=by
    unfold scatter
    rw [h_reversal g u (-u) G]
  rw [S]
  exact conjugate_aux _ _ H

theorem partition_positive_square (g u : ℝ) (l : ℕ) (G : 0<g) (U : u≠0) :
    (partition g u (-u) l)^2/scatter g u (-u)=‖partition g u (-u) l‖^2 := by
  rw [pow_two]
  conv_lhs => lhs; rhs; rw [partition_conjugate g u l G U]
  have N:u≠-u:=by intro E;apply U;linarith
  have H:scatter g u (-u)≠0:=norm_pos_iff.mp (by rw [scatter_unitary g u (-u) G N];norm_num)
  rw [show partition g u (-u) l*(scatter g u (-u)*conj (partition g u (-u) l))=
    (partition g u (-u) l*conj (partition g u (-u) l))*scatter g u (-u) by ring,
    mul_div_cancel_right₀ _ H,Complex.mul_conj']

/-- Real normalized structure weight for the two-excitation contribution,
conditional on the chosen positive finite-g Gaudin determinant. -/
theorem actual_partition_weight (g u D : ℝ) (l : ℕ) (G : 0<g) (U : u≠0) (P : 0<D) :
    (measure g u*measure g (-u):ℝ)*(partition g u (-u) l)^2/
      ((D:ℂ)*scatter g u (-u))=
    ((measure g u*measure g (-u))*‖partition g u (-u) l‖^2/D:ℝ) := by
  have N:u≠-u:=by intro E;apply U;linarith
  push_cast
  calc
    _ = (measure g u*measure g (-u):ℝ)*((partition g u (-u) l)^2/scatter g u (-u))/(D:ℂ) := by push_cast;ring
    _ = _ := by rw [partition_positive_square g u l G U] <;> push_cast <;> rfl

theorem actual_partition_weight_nonneg (g u D : ℝ) (l : ℕ) (G : 0<g) (U : u≠0) (P : 0<D) :
    0≤((measure g u*measure g (-u))*‖partition g u (-u) l‖^2/D:ℝ) := by
  have A:=measure_pos g u G
  have B:=measure_pos g (-u) G
  positivity

#print axioms partition_exact
#print axioms partition_positive_square
#print axioms actual_partition_weight
end AdS5CFT4.Perturbative.Hexagon
