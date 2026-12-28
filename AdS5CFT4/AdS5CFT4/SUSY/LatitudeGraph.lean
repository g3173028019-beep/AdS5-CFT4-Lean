import AdS5CFT4.SUSY.LatitudeOdd
/-! Exact Poincare/conformal graph for the genuine Wilson latitude
with cos θ≠0. The nonzero sin θ imposes precisely one further
four-gamma projection; at sin θ=0 that condition disappears.
The graph is derived from evaluating the actual variation around
the entire circle, not imposed as a separate supersymmetry rule. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def graph(s c:ℝ):M32:=(-((c:ℂ)⁻¹)) • (P*C*D0 s)
lemma PCP:C*P*(P*C)=1:=by
 rw [show C*P*(P*C)=C*(P*P)*C by noncomm_ring,lg_sq 0,mul_one,lg_sq 4]
lemma PCP':P*C*(C*P)=1:=by
 rw [show P*C*(C*P)=P*(C*C)*P by noncomm_ring,lg_sq 4,mul_one,lg_sq 0]
lemma CQP_C:C*Q*P*C=Q*P:=by
 calc
  _=(C*Q)*P*C:=rfl
  _= -(Q*(C*P)*C):=by rw [lg_anti 4 1 (by decide)];noncomm_ring
  _=Q*P*(C*C):=by rw [lg_anti 4 0 (by decide)];noncomm_ring
  _=_:=by rw [lg_sq 4,mul_one]

lemma graph_odd0(s c:ℝ)(hc:c≠0):
 (c:ℂ) • (C*P*graph s c)= -D0 s:=by
 have hC:(c:ℂ)≠0:=by exact_mod_cast hc
 rw [graph,mul_smul_comm,smul_smul,mul_neg,mul_inv_cancel₀ hC,neg_one_smul,
  ←mul_assoc,PCP,one_mul]
lemma graph_odd1(s c:ℝ)(hc:c≠0):
 (c:ℂ) • (C*Q*graph s c)= -(Q*P*D0 s):=by
 have hC:(c:ℂ)≠0:=by exact_mod_cast hc
 rw [graph,mul_smul_comm,smul_smul,mul_neg,mul_inv_cancel₀ hC,neg_one_smul,
  ←mul_assoc,show C*Q*(P*C)*D0 s=(C*Q*P*C)*D0 s by noncomm_ring,CQP_C]
lemma QP_D0(s:ℝ):Q*P*D0 s=(-Complex.I) • P+(s:ℂ) • (B*H):=by
 unfold D0
 rw [mul_add,mul_smul_comm,mul_smul_comm,
     show Q*P*Q=(Q*P)*Q by rfl,lg_anti 1 0 (by decide),neg_mul,
     mul_assoc,lg_sq 1,mul_one,smul_neg,neg_smul,B_H]
 rw [←lg_anti 1 0 (by decide)]
lemma odd1_matrix(s:ℝ):D1 s-Q*P*D0 s=(s:ℂ) • (B-B*H):=by
 rw [D1,QP_D0,smul_sub]
 abel
theorem odd0_iff(s c:ℝ)(hc:c≠0)(u v:V32):
 odd0 s c u v=0↔v=graph s c *ᵥ u:=by
 constructor
 · intro H
   rw [odd0,Matrix.mulVec_mulVec] at H
   have E:=congrArg (fun w:V32=>(P*C) *ᵥ w) H
   simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,PCP',Matrix.one_mulVec,Matrix.mulVec_zero] at E
   have F:=eq_neg_of_add_eq_zero_right E
   have G:=congrArg (fun w:V32=>((c:ℂ)⁻¹) • w) F
   have hC:(c:ℂ)≠0:=by exact_mod_cast hc
   rw [smul_smul,inv_mul_cancel₀ hC,one_smul,smul_neg,←neg_smul] at G
   rw [graph,Matrix.smul_mulVec]
   exact G
 · intro E
   rw [E,odd0,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←Matrix.smul_mulVec,
     graph_odd0 s c hc,Matrix.neg_mulVec,add_neg_cancel]
theorem odd1_graph(s c:ℝ)(hc:c≠0)(u:V32):
 odd1 s c u (graph s c *ᵥ u)=(s:ℂ) • (B *ᵥ (u-H *ᵥ u)):=by
 rw [odd1,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←Matrix.smul_mulVec,graph_odd1 s c hc,
  Matrix.neg_mulVec,←sub_eq_add_neg,←Matrix.sub_mulVec,odd1_matrix,
  Matrix.smul_mulVec,Matrix.sub_mulVec,←Matrix.mulVec_mulVec,Matrix.mulVec_sub]
theorem graph_condition(s c:ℝ)(hs:s^2+c^2=1)(hc:c≠0)(u v:V32):
 latCondition s c u v↔v=graph s c *ᵥ u ∧ (s=0 ∨ H *ᵥ u=u):=by
 rw [actual_latitude_odd s c hs hc,odd0_iff s c hc]
 constructor
 · rintro ⟨E,J⟩
   refine ⟨E,?_⟩
   rw [E,odd1_graph s c hc] at J
   rcases smul_eq_zero.mp J with h|h
   · exact Or.inl (by exact_mod_cast h)
   · have F:=congrArg (fun w:V32=>B *ᵥ w) h
     rw [Matrix.mulVec_mulVec,lg_sq 3,Matrix.one_mulVec,Matrix.mulVec_zero,sub_eq_zero] at F
     exact Or.inr F.symm
 · rintro ⟨E,J⟩
   refine ⟨E,?_⟩
   rw [E,odd1_graph s c hc]
   rcases J with hs|h
   · rw [hs,Complex.ofReal_zero,zero_smul]
   · rw [h,sub_self,Matrix.mulVec_zero,smul_zero]
#print axioms odd0_iff
#print axioms odd1_graph
#print axioms graph_condition
end AdS5CFT4.SUSY.IIBSpin.Latitude
