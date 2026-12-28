import AdS5CFT4.Perturbative.NarainShiftedPoisson
import AdS5CFT4.Perturbative.NarainZeroModeSpectrum

/-! Euclidean winding-saddle Gaussian versus the actual Hamiltonian
momentum and winding trace. The standard compact free-boson zero-mode
normalization √(k/y) (k=R²/α') is the explicit physical determinant
input. All lattice sums and rearrangements are absolutely convergent. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Complex

def windZ(k x y:ℝ):ℂ:=(Real.sqrt (k/y):ℂ)*∑' z:ℤ×ℤ,windWeight k x y z
def hamZ(k x y:ℝ):ℂ:=∑' z:ℤ×ℤ,hamWeight k x y z

def spatialDamp(k y:ℝ)(m:ℤ):ℂ:=cexp (-(Real.pi:ℂ)*(k:ℂ)*(y:ℂ)*(m:ℂ)^2)

theorem wind_factor(k x y:ℝ)(hy:0<y)(m n:ℤ):
    windWeight k x y (m,n)=spatialDamp k y m*shifted (k/y) ((m:ℝ)*x) n:=by
  unfold windWeight windingQuadratic spatialDamp shifted
  rw [←Complex.exp_add]
  congr 1
  push_cast
  have H:(y:ℂ)≠0:=by exact_mod_cast hy.ne'
  field_simp [H]
  ring

theorem ham_factor(k x y:ℝ)(hk:0<k)(hy:0<y)(m n:ℤ):
    hamWeight k x y (m,n)=spatialDamp k y m*phased (k/y) ((m:ℝ)*x) n:=by
  unfold hamWeight spatialDamp phased
  rw [←Complex.exp_add]
  congr 1
  push_cast
  have H:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have Y:(y:ℂ)≠0:=by exact_mod_cast hy.ne'
  field_simp [H,Y]
  ring

theorem winding_row_poisson {k x y:ℝ}(hk:0<k)(hy:0<y)(m:ℤ):
    (Real.sqrt (k/y):ℂ)*(∑' n:ℤ,windWeight k x y (m,n))=
      ∑' n:ℤ,hamWeight k x y (m,n):=by
  simp_rw [wind_factor k x y hy,ham_factor k x y hk hy,tsum_mul_left]
  rw [poisson_shifted (div_pos hk hy)]
  have S:(Real.sqrt (k/y):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (div_pos hk hy)).ne'
  field_simp [S]

theorem winding_hamiltonian_equality {k x y:ℝ}(hk:0<k)(hy:0<y):windZ k x y=hamZ k x y:=by
  unfold windZ hamZ
  rw [(wind_abs (x:=x) hk hy).of_norm.tsum_prod,(ham_abs (x:=x) hk hy).of_norm.tsum_prod,←tsum_mul_left]
  exact tsum_congr (winding_row_poisson hk hy)

/-- The same momentum/winding trace in terms of independently
measured Lorentzian chiral weights. -/
def traceWeight(R α x y:ℝ)(n w:ℤ):ℂ:=
  cexp (-(2*Real.pi*y*(hLeft R α n w+hRight R α n w):ℝ)+
    2*(Real.pi:ℂ)*I*(x:ℂ)*((hLeft R α n w-hRight R α n w):ℝ))

theorem actual_trace_weight {R α:ℝ}(hR:0<R)(hα:0<α)(x y:ℝ)(n w:ℤ):
    traceWeight R α x y n w=hamWeight (R^2/α) x y (w,n):=by
  have ⟨H,P⟩:=chiral_energy hR.ne' hα.ne' 0 n w 0
  rw [physical_energy R 0 hα.ne'] at H
  rw [level_momentum hR.ne' hα.ne'] at P
  unfold traceWeight hamWeight
  rw [←H,←P]
  congr 1
  push_cast
  have RR:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  have AA:(α:ℂ)≠0:=by exact_mod_cast hα.ne'
  field_simp [RR,AA]
  ring

#print axioms actual_trace_weight
#print axioms winding_hamiltonian_equality
end AdS5CFT4.Perturbative.Narain
