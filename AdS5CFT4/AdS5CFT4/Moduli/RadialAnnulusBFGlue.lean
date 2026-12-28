import AdS5CFT4.Moduli.RadialAnnulusZeroMode
/-! BF saturation has a genuine logarithmic radial solution,
zero tangential momentum. Exact gluing remains finite for two
distinct finite walls; no division by nu at nu=0. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Set Real

theorem actual_bf_square {a b c:ℝ}(ab:a<b)(bc:b<c)(A B C:ℝ):
    subtractedAction 0 0 a b (bfSolution a b A B).toProfile+
      subtractedAction 0 0 b c (bfSolution b c B C).toProfile=
      subtractedAction 0 0 a c (bfSolution a c A C).toProfile+
      (1/(b-a)+1/(c-b))*(B-affineV a c A C b)^2:=by
  rw [bf_action ab,bf_action bc,bf_action (ab.trans bc)]
  unfold affineV
  field_simp [(sub_pos.mpr ab).ne',(sub_pos.mpr bc).ne',(sub_pos.mpr (ab.trans bc)).ne'] <;>ring

theorem actual_bf_min {a b c:ℝ}(ab:a<b)(bc:b<c)(A C:ℝ):
    IsLeast (Set.range (fun B=>subtractedAction 0 0 a b (bfSolution a b A B).toProfile+
      subtractedAction 0 0 b c (bfSolution b c B C).toProfile))
      (subtractedAction 0 0 a c (bfSolution a c A C).toProfile):=by
  have p1:=sub_pos.mpr ab
  have p2:=sub_pos.mpr bc
  constructor
  · refine ⟨affineV a c A C b,?_⟩
    dsimp only
    rw [actual_bf_square ab bc]
    ring
  · rintro _ ⟨B,rfl⟩
    dsimp only
    rw [actual_bf_square ab bc]
    have N:0≤(1/(b-a)+1/(c-b))*(B-affineV a c A C b)^2:=by positivity
    linarith

theorem actual_bf_gluing_derivative {a b c:ℝ}(ab:a<b)(bc:b<c)(A C:ℝ):
    affineD a b A (affineV a c A C b)=affineD b c (affineV a c A C b) C:=by
  unfold affineD affineV
  field_simp [(sub_pos.mpr ab).ne',(sub_pos.mpr bc).ne',(sub_pos.mpr (ab.trans bc)).ne'] <;>ring

theorem bf_left_dirichlet_running {a s:ℝ}(hs:a<s)(B:ℝ)(hn:B≠0):
    let F:=bfSolution a s 0 B
    F.d s/F.val s=1/(s-a):=by
  dsimp
  change affineD a s 0 B/affineV a s 0 B s=_
  rw [(bf_endpoints hs 0 B).2]
  unfold affineD
  field_simp [hn,(sub_pos.mpr hs).ne'] <;>ring

theorem true_inverse_log_jet {a s:ℝ}(hs:a<s):
    HasDerivAt (fun t=>1/(t-a)) (-(1/(s-a))^2) s:=by
  convert ((hasDerivAt_const s (1:ℝ)).fun_div ((hasDerivAt_id' s).sub_const a)
    (sub_pos.mpr hs).ne') using 1 <;>field_simp [(sub_pos.mpr hs).ne'] <;>ring

#print axioms actual_bf_square
#print axioms actual_bf_min
#print axioms actual_bf_gluing_derivative
#print axioms bf_left_dirichlet_running
#print axioms true_inverse_log_jet
end AdS5CFT4.Moduli.RadialAnnulus
