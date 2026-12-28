import AdS5CFT4.Protected.SO6SingletNegativeBranch
/-! The small negative branch at actual finite rank and its one-loop
physical anomalous dimension coefficient. Negativity is a dimension
shift in an independent operator space, not a negative state norm. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet

theorem rank_negative_branch(N:ℕ)(h:4≤N):
 ∃ω:ℝ, -40/(N:ℝ)^2<ω∧ω<0∧characteristic ((N:ℝ)⁻¹^2) ω=0∧
    |(N:ℝ)^2*ω+20|≤2000/(N:ℝ)^2:=by
 have H:4≤(N:ℝ):=by exact_mod_cast h
 have N0:0<(N:ℝ):=by linarith
 let u:ℝ:=(N:ℝ)⁻¹^2
 have U:0<u:=by unfold u;positivity
 have V:u≤1/16:=by
   unfold u
   rw [inv_pow,←one_div]
   apply (div_le_iff₀ (by positivity : 0<(N:ℝ)^2)).2
   nlinarith
 obtain ⟨y,HL,HR,E,J⟩:=actual_small_root u U V
 refine ⟨u*y,?_,mul_neg_of_pos_of_neg U HR,J,?_⟩
 · have B:=mul_lt_mul_of_pos_left HL U
   simpa [u,inv_pow,div_eq_mul_inv,mul_comm] using B
 · have E0:=small_root_error u y U.le V HL.le HR.le E
   have M:(N:ℝ)^2*(u*y)=y:=by
     unfold u;field_simp [N0.ne']
   rw [M]
   simpa [u,inv_pow,div_eq_mul_inv] using E0

#print axioms rank_negative_branch
end AdS5CFT4.Protected.SixSinglet
