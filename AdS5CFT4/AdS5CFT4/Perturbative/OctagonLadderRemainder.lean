import AdS5CFT4.Perturbative.OctagonLadderPolynomials
/-! Genuine fixed-order ladder asymptotic, with errors vanishing
even after multiplication by any fixed power of the rapidity h.
This stronger condition is needed when squaring the divergent
one-loop ladder in the connected two-loop logarithm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.BES (zeta)
open scoped Topology

theorem expDecay:Tendsto (fun h:ℝ=>exp (-h)) atTop (𝓝 0):=by
  simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 0

theorem disc_limit:Tendsto discriminantInv atTop (𝓝 1):=by
  unfold discriminantInv
  have A: Tendsto ((fun x:ℝ=>1+exp (-x))/(fun x:ℝ=>1-exp (-x))) atTop (𝓝 1):=by
    simpa only [add_zero,sub_zero,div_one] using
      (expDecay.const_add 1).div (expDecay.const_sub 1) (by norm_num)
  exact A.congr (fun _=>rfl)

theorem weighted_disc(n:ℕ):
    Tendsto (fun h:ℝ=>h^n*(discriminantInv h-1)) atTop (𝓝 0):=by
  have T: Tendsto (fun h:ℝ=>2*(h^n*exp (-h))/(1-exp (-h))) atTop (𝓝 0):=by
    have A:=((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul 2).div
      (expDecay.const_sub 1) (by norm_num)
    apply (show Tendsto ((fun h:ℝ=>2*(h^n*exp (-h)))/(fun h:ℝ=>1-exp (-h))) atTop (𝓝 0) by simpa using A).congr
    intro h; rfl
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h H
  unfold discriminantInv
  have A:exp (-h)<1:=exp_lt_one_iff.mpr (by linarith)
  field_simp [show 1-exp (-h)≠0 by linarith]
  ring

theorem weighted_tail(k n:ℕ):
    Tendsto (fun h:ℝ=>h^n*shiftedInt k (-h)) atTop (𝓝 0):=by
  have T: Tendsto (fun h:ℝ=>(k.factorial:ℝ)*(h^n*exp (-h))) atTop (𝓝 0):=by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (k.factorial:ℝ)
  apply squeeze_zero' _ _ T
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with h H
    exact mul_nonneg (pow_nonneg H _) (shiftedInt_nonneg k (-h))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with h H
    calc
      _≤h^n*(exp (-h)*(k.factorial:ℝ)):=mul_le_mul_of_nonneg_left (shiftedInt_bound k (-h)) (pow_nonneg H _)
      _=_:=by ring

theorem discP1(n:ℕ):
    Tendsto (fun h:ℝ=>h^n*((discriminantInv h-1)*P1 h)) atTop (𝓝 0):=by
  have A: Tendsto (fun h:ℝ=>h^(n+2)*(discriminantInv h-1)+
      (2*zeta 2)*(h^n*(discriminantInv h-1))) atTop (𝓝 0):=by
    simpa using (weighted_disc (n+2)).add ((weighted_disc n).const_mul (2*zeta 2))
  apply A.congr
  intro h;unfold P1;rw [pow_add];ring

theorem discP2(n:ℕ):
    Tendsto (fun h:ℝ=>h^n*((discriminantInv h-1)*P2 h)) atTop (𝓝 0):=by
  have A: Tendsto (fun h:ℝ=>h^(n+4)*(discriminantInv h-1)/4+
      (3*zeta 2)*(h^(n+2)*(discriminantInv h-1))+
      ((21/2)*zeta 4)*(h^n*(discriminantInv h-1))) atTop (𝓝 0):=by
    simpa using (((weighted_disc (n+4)).div_const 4).add
      ((weighted_disc (n+2)).const_mul (3*zeta 2))).add ((weighted_disc n).const_mul ((21/2)*zeta 4))
  apply A.congr
  intro h;unfold P2;rw [pow_add h n 4,pow_add h n 2];ring

theorem discP3(n:ℕ):
    Tendsto (fun h:ℝ=>h^n*((discriminantInv h-1)*P3 h)) atTop (𝓝 0):=by
  have A: Tendsto (fun h:ℝ=>h^(n+6)*(discriminantInv h-1)/36+
      ((5/6)*zeta 2)*(h^(n+4)*(discriminantInv h-1))+
      ((35/2)*zeta 4)*(h^(n+2)*(discriminantInv h-1))+
      ((155/4)*zeta 6)*(h^n*(discriminantInv h-1))) atTop (𝓝 0):=by
    simpa using ((((weighted_disc (n+6)).div_const 36).add
      ((weighted_disc (n+4)).const_mul ((5/6)*zeta 2))).add
      ((weighted_disc (n+2)).const_mul ((35/2)*zeta 4))).add ((weighted_disc n).const_mul ((155/4)*zeta 6))
  apply A.congr
  intro h;unfold P3;rw [pow_add h n 6,pow_add h n 4,pow_add h n 2];ring

theorem phi1_remainder(n:ℕ):
    Tendsto (fun h:ℝ=>h^n*(phi1 (massRatio h)-P1 h)) atTop (𝓝 0):=by
  have A: Tendsto (fun h:ℝ=>h^n*((discriminantInv h-1)*P1 h)-
      4*(discriminantInv h*(h^n*shiftedInt 1 (-h)))) atTop (𝓝 0):=by
    simpa using (discP1 n).sub ((disc_limit.mul (weighted_tail 1 n)).const_mul 4)
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h H
  rw [phi1_exact h H];ring

theorem phi2_remainder(n:ℕ):
    Tendsto (fun h:ℝ=>h^n*(phi2 (massRatio h)-P2 h)) atTop (𝓝 0):=by
  have A: Tendsto (fun h:ℝ=>h^n*((discriminantInv h-1)*P2 h)-
      2*(discriminantInv h*(h^n*shiftedInt 3 (-h)))) atTop (𝓝 0):=by
    simpa using (discP2 n).sub ((disc_limit.mul (weighted_tail 3 n)).const_mul 2)
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h H
  rw [phi2_exact h H];ring

theorem phi3_remainder(n:ℕ):
    Tendsto (fun h:ℝ=>h^n*(phi3 (massRatio h)-P3 h)) atTop (𝓝 0):=by
  have A: Tendsto (fun h:ℝ=>h^n*((discriminantInv h-1)*P3 h)-
      (discriminantInv h*(h^n*shiftedInt 5 (-h)))/3) atTop (𝓝 0):=by
    simpa using (discP3 n).sub ((disc_limit.mul (weighted_tail 5 n)).div_const 3)
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h H
  rw [phi3_exact h H];ring

#print axioms phi1_remainder
#print axioms phi2_remainder
#print axioms phi3_remainder
end AdS5CFT4.Perturbative.Octagon
