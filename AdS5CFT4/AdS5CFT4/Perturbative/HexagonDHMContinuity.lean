import AdS5CFT4.Perturbative.HexagonDHMCharge

/-! Actual local uniform absolute convergence of the physical real
rapidity BES phase, including the diagonal. No continuity of a
crossed dressing function is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hexagon
open Complex BES Set Filter
open scoped ComplexConjugate Topology

theorem qr_cont (g : ℝ) (n : ℕ) (G : 0<g) : Continuous (fun u=>qr g u n) := by
  unfold qr qc exteriorCharge
  have A:Continuous (fun u=>(xp g u)⁻¹):=(xp_cont g G).inv₀ (fun u=>xp_ne g u G)
  have B:Continuous (fun u=>(xm g u)⁻¹):=(xm_cont g G).inv₀ (fun u=>xm_ne g u G)
  exact Complex.continuous_re.comp (continuous_const.mul ((A.pow _).sub (B.pow _)))

theorem dterm_cont (g u : ℝ) (k : ℕ×ℕ) (G : 0<g) :
    Continuous (fun v=>dterm g u v k) := by
  unfold dterm
  exact continuous_const.mul (qr_cont g k.2 G)

theorem delta_right_cont (g u : ℝ) (G : 0<g) : Continuous (delta g u) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let R:=max ‖xp g u‖⁻¹ ‖xp g v‖⁻¹
  have U : ‖xp g u‖⁻¹<1 := (inv_lt_one₀ (by have := (xp_spec g u G).1; positivity)).mpr (xp_spec g u G).1
  have V : ‖xp g v‖⁻¹<1 := (inv_lt_one₀ (by have := (xp_spec g v G).1; positivity)).mpr (xp_spec g v G).1
  have H : R<1:=max_lt U V
  let r:ℝ:=(R+1)/2
  have R0 : 0≤R := (by positivity : 0≤‖xp g u‖⁻¹).trans (le_max_left _ _)
  have P:0≤r:=by unfold r; positivity
  have Q:r<1:=by unfold r; linarith
  have B:R<r:=by unfold r; linarith
  let D:Set ℝ:={w|‖xp g w‖⁻¹<r}
  have C:Continuous (fun w=>‖xp g w‖⁻¹):=
    (xp_cont g G).norm.inv₀ (fun w=>norm_ne_zero_iff.mpr (xp_ne g w G))
  have O:IsOpen D := isOpen_lt C continuous_const
  have M:v∈D:=(le_max_right _ _).trans_lt B
  have S:Summable (fun n:ℕ=>r^(n+1)):=by
    simpa only [pow_succ] using (summable_geometric_of_lt_one P Q).mul_right r
  have K:=S.mul_of_nonneg S (fun _=>by positivity) (fun _=>by positivity)
  have A:ContinuousOn (delta g u) D := by
    unfold delta
    apply continuousOn_tsum (fun k=>(dterm_cont g u k G).continuousOn)
      (K.mul_left (32*g^2*zeta 2))
    intro k w hw
    exact dterm_bound g u w k G ((le_max_left _ _).trans B.le) (show ‖xp g w‖⁻¹≤r from hw.le)
  exact (A v M).continuousAt (O.mem_nhds M)

theorem sigma_right_cont (g u : ℝ) (G : 0<g) : Continuous (sigma g u) := by
  unfold sigma
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (delta_right_cont g u G)))

theorem sigma_conj_exchange (g u v : ℝ) : sigma g v u=conj (sigma g u v) := by
  unfold sigma
  rw [delta_exchange,←Complex.exp_conj]
  congr 1
  simp [map_mul,Complex.conj_I,Complex.conj_ofReal]

#print axioms delta_right_cont
#print axioms sigma_conj_exchange
end AdS5CFT4.Perturbative.Hexagon
