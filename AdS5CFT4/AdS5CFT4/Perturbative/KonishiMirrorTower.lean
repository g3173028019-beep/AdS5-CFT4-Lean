import AdS5CFT4.Perturbative.KonishiChargeReduction
import Mathlib.Analysis.PSeries

/-! # The convergent sum of actual four-loop mirror momentum integrals

The exceptional charge Q=1 provides the finite boundary term 324.
The two transcendental constants are ordinary convergent Dirichlet
series from Q=1, not abstract formal parameters. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi
open Real Filter MeasureTheory Finset
open scoped Topology
set_option linter.unusedSimpArgs false

def zTerm (s n : ℕ) : ℝ :=1/((n:ℝ)+1)^s
def zeta (s : ℕ) : ℝ :=∑' n,zTerm s n
def wrap :=324+864*zeta 3-1440*zeta 5

theorem zsum {s : ℕ} (H : 1<s) : HasSum (zTerm s) (zeta s):=by
  have A := Real.summable_one_div_nat_pow.mpr H
  have B:=A.comp_injective (i:=fun n:ℕ=>n+1) (fun a b e=>by dsimp at e;omega)
  apply Summable.hasSum
  change Summable (fun n:ℕ=>1/((n:ℝ)+1)^s)
  simpa [Function.comp_def] using B

theorem ends : Tendsto K atTop (𝓝 0):=by
  have AH0 : Tendsto AH atTop (𝓝 0):=by
    have C : ContinuousAt (fun x:ℝ=>1296*x/(3+x^2)) 0:=by fun_prop (disch:=norm_num)
    have A:=C.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
    norm_num at A
    apply A.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with q Q
    unfold AH f0;dsimp;field_simp [Q.ne']
  have BH0 : Tendsto (fun x:ℝ=>BH (dm (-x))) atTop (𝓝 0):=by
    have F : Tendsto (fun x:ℝ=>(dm (-x))⁻¹) atTop (𝓝 0):=by
      apply tendsto_inv_atTop_zero.comp
      refine tendsto_atTop_mono' _ ?_ (tendsto_id : Tendsto (fun x:ℝ=>x) atTop atTop)
      filter_upwards [eventually_ge_atTop (2:ℝ)] with x H;change x≤dm (-x);unfold dm;nlinarith [mul_nonneg (show 0≤x-1 by linarith) (show 0≤3*x-1 by linarith)]
    have C : ContinuousAt (fun z:ℝ=>2592*z-6480*z^2+3888*z^3-648*z^4) 0:=by fun_prop
    have A:=C.tendsto.comp F;norm_num at A
    apply A.congr;intro q;unfold BH numB;dsimp;field_simp [(always_pos (-q)).ne']
  have M : Tendsto (fun q:ℝ=>q-1) atTop atTop:=by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  change Tendsto (fun x=>AH x-AH (x-1)+BH (dm (-x))) atTop (𝓝 0)
  simpa [Function.comp_def] using (AH0.sub (AH0.comp M)).add BH0

theorem kernel_le (n : ℕ) (q : ℝ) : kernel n q≤0:=by
  cases n with
  | zero=>unfold kernel oneRaw;exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg (by positivity) (quart_pos (h:=2) (by norm_num) q).le)
  | succ n=>
    let Q:ℝ:=n+2;change raw Q (q^2)≤0
    have H : 1<Q:=by dsimp [Q];linarith [Nat.cast_nonneg (α:=ℝ) n]
    unfold raw;apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (quart_pos (h:=Q-1) (by linarith) q).le) (quart_pos (h:=Q+1) (by linarith) q).le

theorem tower : HasSum (fun n:ℕ=>(∫q:ℝ,kernel n q)/(2*π)) wrap:=by
  let k:=fun n:ℕ=>K ((n:ℝ)+1)
  let Z:=fun n:ℕ=>864*zTerm 3 n-1440*zTerm 5 n
  have ZZ : HasSum Z (864*zeta 3-1440*zeta 5):=((zsum (s:=3) (by norm_num)).mul_left 864).sub ((zsum (s:=5) (by norm_num)).mul_left 1440)
  have N : Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have K0 : k 0= -324:=by norm_num [k,K,AH,BH,dm,numB,f0]
  have S (n:ℕ) : (∫q:ℝ,kernel n q)/(2*π)= (k (n+1)-k n)+Z n:=by
    rw [(mirror_integral n).2,charge_step (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
    simp only [k,Z,zTerm,Nat.cast_add,Nat.cast_one];ring
  have L := ((ends.comp N).sub (tendsto_const_nhds (x:=k 0))).add ZZ.tendsto_sum_nat
  have V : Tendsto (fun N:ℕ=>∑ n∈range N, (∫q:ℝ,kernel n q)/(2*π)) atTop (𝓝 wrap):=by
    rw [K0] at L;convert L using 1
    · funext n;simp only [S,sum_add_distrib];rw [sum_range_sub k n,K0];rfl
    · unfold wrap;ring
  have F (n:ℕ) : 0≤-((∫q:ℝ,kernel n q)/(2*π)):=neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (integral_nonpos (kernel_le n)) (by positivity))
  have Fsum:= (hasSum_iff_tendsto_nat_of_nonneg F (-wrap)).mpr (by simpa only [sum_neg_distrib] using V.neg)
  simpa using Fsum.neg

end AdS5CFT4.Perturbative.Konishi
#print axioms AdS5CFT4.Perturbative.Konishi.tower
