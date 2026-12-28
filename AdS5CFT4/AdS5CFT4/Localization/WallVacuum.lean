import AdS5CFT4.Localization.WallZeroIntegral
import AdS5CFT4.Localization.WallConfluent
/-! # Exact all-zero T[SU(N)] partition function, as the original integral
The first limit is taken along a regular path using the determinant;
the second, independently, through the nested Lebesgue integrals.
Equality of their limits establishes the zero-source value rather
than assigning a quotient of two vanishing determinants. -/
open Real Finset Matrix MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WallVacuum
open WallHyper WallQuiver WallEnvelope WallRootLimit WallConfluent WallZeroIntegral
theorem roots_congr {n:ℕ}{R:Type*}[CommMonoid R](f g:Fin n→Fin n→R)(H:∀i j,i<j→f i j=g i j):rootProd f=rootProd g:=by
  unfold rootProd;apply prod_congr rfl;intro i _;apply prod_congr rfl;intro j J;exact H i j (mem_filter.mp J).2
theorem regular {n:ℕ}{u:ℝ}(U:0< u):
    Z n (line n 0 u) (line n 0 u)=rootProd (fun i j:Fin n ↦pair i.val j.val u):=by
  let m:=line n 0 u
  have I:Function.Injective m:=line_inj 0 U
  have E:=WallClosed.cleared m m I
  have J:(A m m).det=rootProd (fun i j:Fin n ↦Complex.I*((s (m j-m i):ℝ):ℂ)^2*pair i.val j.val u):=by
    change (A m (line n 0 u)).det=_
    rw [linear_det,WallZeroIntegral.plane_zero,one_mul,det_vandermonde];simp_rw [←filter_lt_eq_Ioi]
    apply roots_congr;intro i j H
    simpa [m,line] using WallConfluent.divided (show i.val<j.val from H) U
  have F:rootProd (fun i j:Fin n ↦Complex.I*((s (m j-m i):ℝ):ℂ)^2*pair i.val j.val u)=
    (Complex.I^(n.choose 2)*(Δ m:ℂ)*(Δ m:ℂ))*rootProd (fun i j:Fin n ↦pair i.val j.val u):=by
    rw [product,product,WallRootLimit.const]
    unfold rootProd Δ AdS4CFT3.QuantumGas.pairProd
    simp only [Complex.ofReal_prod,Finset.prod_pow];ring
  rw [J,F] at E
  have D:(Δ m:ℂ)≠0:=by exact_mod_cast Δ_nonzero I
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) D) D) E
theorem superG(n:ℕ):WallFreeRate.G (n+1)=n.superFactorial:=by
  induction n with
  |zero=>simp [WallFreeRate.G,Nat.superFactorial]
  |succ n ih=>
    unfold WallFreeRate.G at *;rw [prod_range_succ,ih,Nat.superFactorial_succ];push_cast;ring
theorem scale(n:ℕ):rootProd (fun i j:Fin n ↦((q*((j:ℝ)-(i:ℝ)):ℝ):ℂ)⁻¹)=(WallFreeRate.value n:ℂ):=by
  have H:rootProd (fun i j:Fin n ↦((j:ℝ):ℂ)-((i:ℝ):ℂ))=(WallFreeRate.G n:ℂ):=by
    cases n with
    |zero=>simp [rootProd,WallFreeRate.G]
    |succ n=>
      rw [superG];push_cast
      rw [←Matrix.det_vandermonde_id_eq_superFactorial (R:=ℂ) n,Matrix.det_vandermonde]
      simp [rootProd,filter_lt_eq_Ioi]
  unfold WallFreeRate.value;push_cast
  rw [show rootProd (fun i j:Fin n ↦((q:ℂ)*((j:ℂ)-(i:ℂ)))⁻¹)=
    (rootProd (fun i j:Fin n ↦(q:ℂ)*((j:ℂ)-(i:ℂ))))⁻¹ by unfold rootProd;simp_rw [Finset.prod_inv_distrib],product,WallRootLimit.const]
  convert congrArg Inv.inv (congrArg (fun u:ℂ ↦(q:ℂ)^(n.choose 2)*u) H) using 1 <;> simp [q]
theorem massless(n:ℕ):Z n 0 0=(WallFreeRate.value n:ℂ):=by
  have mseq(k:ℕ)(i:Fin n):line n 0 (t k) i=t k*i:=by simp [line]
  have Q:∀k i,|line n 0 (t k) i|≤(n:ℝ):=by
    intro k i;rw [mseq,abs_of_nonneg (mul_nonneg (tpos k).le (show 0≤(i:ℝ) by positivity))]
    have T:t k≤ 1:=by unfold t;rw [div_le_one (by positivity)];linarith [show 0≤(k:ℝ) by positivity]
    have I:(i:ℝ)≤(n:ℝ):=by exact_mod_cast i.isLt.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr T) (show 0≤(i:ℝ) by positivity),I]
  have A:=approach (fun k ↦line n 0 (t k)) (0:E n) 0 n Q (fun i ↦by simp only [mseq,Pi.zero_apply];simpa using tlim.mul_const (i:ℝ))
  have R:Tendsto (fun k ↦rootProd (fun i j:Fin n ↦pair i.val j.val (t k))) atTop (𝓝 (WallFreeRate.value n:ℂ)):=by
    rw [←scale];unfold rootProd;apply tendsto_finsetProd;intro i _;apply tendsto_finsetProd;intro j J
    exact (single (show i.val<j.val from (mem_filter.mp J).2)).comp tlim
  have E(k:ℕ):Z n (line n 0 (t k)) (ray n 0 k)=rootProd (fun i j:Fin n ↦pair i.val j.val (t k)):=by simpa [ray] using regular (n:=n) (tpos k)
  simp_rw [E] at A;exact tendsto_nhds_unique A R
theorem boundary_free:Tendsto (fun n:ℕ ↦ -Real.log ‖Z n 0 0‖/((n:ℝ)^2*Real.log n)) atTop (𝓝 (1/2)):=by
  have P(n:ℕ):0<WallFreeRate.value n:=by unfold WallFreeRate.value;positivity [WallFreeRate.Gpos n]
  simpa only [massless,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (P _)] using WallFreeRate.rate
#print axioms massless
#print axioms boundary_free
end AdS5CFT4.Localization.WallVacuum
