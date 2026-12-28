import AdS5CFT4.Localization.BlackR4Contraction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
/-! Abstract finite-index continuity of the original quartic contraction,
so concrete Ten-frame finite enumerations are not unfolded inside the
topological proof. Independent of the physical choice of dimension. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitonCubic
open Filter Finset
open scoped Topology BigOperators
open AdS5CFT4.Localization.BlackR4Contraction

theorem quartic_contraction_tendsto {ι α:Type*}[Fintype ι][DecidableEq ι]
    {F:Filter α}{C:α→Tensor ι ℝ}{D:Tensor ι ℝ}
    (h:∀a b c d,Tendsto (fun t=>C t a b c d) F (𝓝 (D a b c d))):
    Tendsto (fun t=>twiceW (C t)/2) F (𝓝 (twiceW D/2)):=by
  have A1(a b p q:ι): Tendsto (fun t=>A (C t) a b p q) F (𝓝 (A D a b p q)):=by
    unfold A
    exact tendsto_finsetSum _ (fun m _=>tendsto_finsetSum _ (fun n _=>(h a m n b).mul (h p m n q)))
  have B1(a b p q:ι): Tendsto (fun t=>B (C t) a b p q) F (𝓝 (B D a b p q)):=by
    unfold B
    exact tendsto_finsetSum _ (fun m _=>tendsto_finsetSum _ (fun n _=>(h a b m n).mul (h p q m n)))
  have F1: Tendsto (fun t=>first (C t)) F (𝓝 (first D)):=by
    unfold first
    exact tendsto_finsetSum _ (fun a _=>tendsto_finsetSum _ (fun b _=>tendsto_finsetSum _
      (fun p _=>tendsto_finsetSum _ (fun q _=>(A1 a b p q).mul (A1 a p q b)))))
  have F2: Tendsto (fun t=>second (C t)) F (𝓝 (second D)):=by
    unfold second
    exact tendsto_finsetSum _ (fun a _=>tendsto_finsetSum _ (fun b _=>tendsto_finsetSum _
      (fun p _=>tendsto_finsetSum _ (fun q _=>(B1 a b p q).mul (A1 a p q b)))))
  unfold twiceW
  exact ((tendsto_const_nhds.mul F1).add F2).div_const 2

theorem quartic_peano {ι:Type*}[Fintype ι][DecidableEq ι]
    {C:ℝ→Tensor ι ℝ}{D:Tensor ι ℝ}{v:ℝ→ℝ}(Z:C 0=0)
    (J:∀a b c d,HasDerivAt (fun t=>C t a b c d) (D a b c d) 0)(V:ContinuousAt v 0):
    Tendsto (fun t=>v t*(twiceW (C t)/2)/t^4) (𝓝[≠] 0) (𝓝 (v 0*(twiceW D/2))):=by
  let U:=fun (t:ℝ) (a b c d:ι)=>C t a b c d/t
  have h(a b c d:ι):Tendsto (fun t=>U t a b c d) (𝓝[≠] 0) (𝓝 (D a b c d)):=by
    have Q:=(J a b c d).tendsto_slope_zero
    simpa only [U,zero_add,Z,Pi.zero_apply,sub_zero,smul_eq_mul,←div_eq_inv_mul] using Q
  have G: Tendsto (fun t=>v t*(twiceW (U t)/2)) (𝓝[≠] 0) (𝓝 (v 0*(twiceW D/2))):=
    (V.tendsto.mono_left nhdsWithin_le_nhds).mul (quartic_contraction_tendsto h)
  apply G.congr'
  filter_upwards [self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with t ht
  have hn:t≠0:=ht
  have H:C t=(fun a b c d=>t*U t a b c d):=by
    funext a b c d
    unfold U
    field_simp [hn]
  have E:twiceW (C t)=t^4*twiceW (U t):=by
    nth_rw 1 [H]
    exact scaleW t _
  rw [E]
  field_simp [hn]

theorem quartic_lower_vanish {ι:Type*}[Fintype ι][DecidableEq ι]
    {C:ℝ→Tensor ι ℝ}{D:Tensor ι ℝ}{v:ℝ→ℝ}(Z:C 0=0)
    (J:∀a b c d,HasDerivAt (fun t=>C t a b c d) (D a b c d) 0)(V:ContinuousAt v 0)
    (k:ℕ)(hk:k<4):
    Tendsto (fun t=>v t*(twiceW (C t)/2)/t^k) (𝓝[≠] 0) (𝓝 0):=by
  have U:=quartic_peano Z J V
  have E:0<4-k:=Nat.sub_pos_of_lt hk
  have P:Tendsto (fun t:ℝ=>t^(4-k)) (𝓝[≠] 0) (𝓝 (0:ℝ)):=
    by
      have C:ContinuousAt (fun t:ℝ=>t^(4-k)) 0:=by fun_prop
      simpa only [zero_pow E.ne'] using C.tendsto.mono_left
        (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have M:=U.mul P
  rw [mul_zero] at M
  apply M.congr'
  filter_upwards [self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with t ht
  have hn:t≠0:=ht
  have he:k+(4-k)=4:=Nat.add_sub_of_le hk.le
  have Q:t^4=t^k*t^(4-k):=by rw [←pow_add,he]
  rw [Q]
  field_simp [hn]

#print axioms quartic_peano
#print axioms quartic_lower_vanish
#print axioms quartic_contraction_tendsto
end AdS5CFT4.Gauge.GravitonCubic
