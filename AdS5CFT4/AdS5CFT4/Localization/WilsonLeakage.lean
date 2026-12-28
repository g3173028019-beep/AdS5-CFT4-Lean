import AdS5CFT4.Localization.ConnectedKernel

/-! # Uniform O(1) variance for unnormalized planar-source traces
The N-body Vandermonde correlations do not contribute an arbitrary O(N)
error. The exact Christoffel–Darboux boundary leaves only the two Fermi
surface orbitals n,n+1, with integrable nonnegative product bounds. -/
open Real Filter Set Finset MeasureTheory Matrix
open scoped Topology BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.HermiteKernel
open WilsonMultiplicative ExteriorWilson DoubleWilson

def major (n : ℕ) (t : ℝ) (z : ℝ×ℝ) :=
  tensor (n+1) (n+1) n n (2*t) 0 z + tensor n n (n+1) (n+1) (2*t) 0 z +
  tensor (n+1) (n+1) n n 0 (2*t) z + tensor n n (n+1) (n+1) 0 (2*t) z

private theorem major_int (n : ℕ) (t : ℝ) : Integrable (major n t) plane :=
  (((tensor_int ..).add (tensor_int ..)).add (tensor_int ..)).add (tensor_int ..)

private theorem orbital_zero (n : ℕ) : hermiteGram n n 0/(n.factorial:ℝ)=1 := by
  simp [hermiteGram_zero_source,Nat.factorial_ne_zero]

private theorem int_major (n : ℕ) (t : ℝ) :
    (∫ z,major n t z ∂plane)=2*(orbital n (2*t)+orbital (n+1) (2*t)) := by
  let a := tensor (n+1) (n+1) n n (2*t) 0
  let b := tensor n n (n+1) (n+1) (2*t) 0
  let c := tensor (n+1) (n+1) n n 0 (2*t)
  let d := tensor n n (n+1) (n+1) 0 (2*t)
  have ia : Integrable a plane := tensor_int ..
  have ib : Integrable b plane := tensor_int ..
  have ic : Integrable c plane := tensor_int ..
  have id : Integrable d plane := tensor_int ..
  have iab : Integrable (fun z ↦ a z+b z) plane := ia.add ib
  have iabc : Integrable (fun z ↦ a z+b z+c z) plane := iab.add ic
  change (∫ z,a z+b z+c z+d z ∂plane)=_
  rw [integral_add iabc id,integral_add iab ic,integral_add ia ib]
  dsimp only [a,b,c,d]
  simp only [tensor_integral,orbital_zero,one_mul,mul_one,orbital];ring

private theorem wedge_le (n : ℕ) (x y : ℝ) :
    (wedge n x y/(n.factorial:ℝ))^2 ≤ 2*(n+1:ℝ)*
      (orbitalTest (n+1) (n+1) 0 x*orbitalTest n n 0 y+
       orbitalTest n n 0 x*orbitalTest (n+1) (n+1) 0 y) := by
  simp only [orbitalTest,zero_mul,exp_zero,mul_one,wedge,Nat.factorial_succ]
  push_cast
  field_simp
  nlinarith only [sq_nonneg (hfun (n+1) x*hfun n y+hfun n x*hfun (n+1) y)]

theorem kernel_leakage {t : ℝ} (ht : 0≤t) (n : ℕ) (z : ℝ×ℝ) :
    difference (n+1) t z≤2*(n+1:ℝ)*t^2*major n t z := by
  let m := exp (2*t*z.1)+exp (2*t*z.2)
  have hm : 0≤m := by unfold m;positivity
  calc
    _≤ t^2*m*((z.1-z.2)*kernel (n+1) z.1 z.2)^2 := by
      apply (mul_le_mul_of_nonneg_right (exp_secant_sq ht z.1 z.2) (sq_nonneg _)).trans_eq
      unfold m;ring
    _≤ t^2*m*(2*(n+1:ℝ)*(orbitalTest (n+1) (n+1) 0 z.1*orbitalTest n n 0 z.2+
        orbitalTest n n 0 z.1*orbitalTest (n+1) (n+1) 0 z.2)) := by
      rw [christoffel_darboux]
      exact mul_le_mul_of_nonneg_left (wedge_le n ..) (mul_nonneg (sq_nonneg _) hm)
    _=_ := by unfold major m tensor orbitalTest;simp only [zero_mul,exp_zero,mul_one];ring

theorem connected_Fermi_bound (n : ℕ) {t : ℝ} (ht : 0≤t) :
    connected (n+1) t t≤2*(n+1:ℝ)*t^2*(orbital n (2*t)+orbital (n+1) (2*t)) := by
  have H := integral_mono (diff_int (n+1) t) ((major_int n t).const_mul (2*(n+1:ℝ)*t^2))
    (kernel_leakage ht n)
  rw [connected_pair (Nat.succ_pos n),integral_const_mul,int_major] at H
  linarith only [H]

theorem connected_planar_bound {u : ℝ} (hu : 0≤u) {N : ℕ} (hN : 0<N) :
    connected N (sqrt (u/N)) (sqrt (u/N)) ≤ 4*u*exp (6*u) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let t := sqrt (u/(n+1:ℕ))
  have hn : (0:ℝ)<(n+1:ℕ) := by positivity
  have eq : ((n+1:ℕ):ℝ)*t^2=u := by rw [show t^2=u/(n+1:ℕ) from sq_sqrt (by positivity)];field_simp
  have e : t^2≤u := by
    have hh : (1:ℝ)≤(n+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg t)]
  have q (m : ℕ) (hm : m≤n+1) : orbital m (2*t)≤exp (6*u) := by
    apply (orbital_upper ..).trans
    rw [←exp_add]
    apply exp_le_exp.mpr
    have h : (m:ℝ)≤(n+1:ℕ) := by exact_mod_cast hm
    nlinarith only [eq,e,mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)]
  have h := connected_Fermi_bound n (sqrt_nonneg (u/(n+1:ℕ)))
  change connected (n+1) t t≤_
  change connected (n+1) t t≤2*(n+1:ℝ)*t^2*_ at h
  have he : 2*(n+1:ℝ)*t^2=2*u := by push_cast at eq;linarith
  rw [he] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (q n (Nat.le_succ _)) (q (n+1) le_rfl))
    (by positivity : (0:ℝ)≤2*u)).trans_eq (by ring))

#print axioms connected_planar_bound
end AdS5CFT4.Localization.HermiteKernel
