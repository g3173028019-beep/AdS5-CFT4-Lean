import AdS5CFT4.SUSY.AdSKosmannLorentzWave
/-! Actual spin matrices already measured from the geometry satisfy
the entire Lorentz bracket and its action on the two chiral seed
mixing gamma matrices; no abstract Lie-algebra representation axiom. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
def metricDelta(i j:Fin 4):ℂ:=if i=j then η i.castSucc else 0
lemma metricDelta_read(i k:Fin 4):
 (η i.castSucc:ℂ)*(translation k i.castSucc:ℂ)=metricDelta i k:=by
 by_cases H:i=k
 · subst k;simp [metricDelta,translation,de]
 · simp [metricDelta,translation,de,H]
lemma lower_pair_cliff(i j:Fin 4):
 gLower i.castSucc*gLower j.castSucc+gLower j.castSucc*gLower i.castSucc=
    (2*metricDelta i j) • (1:M):=by
 rw [lower_cliff]
 by_cases H:i=j
 · subst j;simp [metricDelta]
 · simp [metricDelta,H]
lemma lower_pair_forward(i j:Fin 4):
 gLower i.castSucc*gLower j.castSucc=
    metricDelta i j • (1:M)+(2:ℂ) • lorentzSpin i j:=by
 have H:=lower_pair_cliff i j
 have E: gLower i.castSucc*gLower j.castSucc=
  (1/2:ℂ) • (gLower i.castSucc*gLower j.castSucc+gLower j.castSucc*gLower i.castSucc)+
  (1/2:ℂ) • (gLower i.castSucc*gLower j.castSucc-gLower j.castSucc*gLower i.castSucc):=by module
 rw [E,H,lorentzSpin]
 simp only [smul_smul]
 module
lemma lower_pair_backward(i j:Fin 4):
 gLower j.castSucc*gLower i.castSucc=metricDelta i j • (1:M)-(2:ℂ) • lorentzSpin i j:=by
 have H:=lower_pair_cliff i j
 have E: gLower j.castSucc*gLower i.castSucc=
   (gLower i.castSucc*gLower j.castSucc+gLower j.castSucc*gLower i.castSucc)-
   gLower i.castSucc*gLower j.castSucc:=by abel
 rw [E,H,lower_pair_forward]
 module
theorem lorentz_gamma_bracket(i j k:Fin 4):
 lorentzSpin i j*gLower k.castSucc-gLower k.castSucc*lorentzSpin i j=
  metricDelta j k • gLower i.castSucc-metricDelta i k • gLower j.castSucc:=by
 simpa only [slash_translation,metricDelta_read] using lorentz_comm_gamma i j (translation k)
lemma deriv_comm(A B C:M):
 A*(B*C-C*B)-(B*C-C*B)*A=
 (A*B-B*A)*C+B*(A*C-C*A)-(A*C-C*A)*B-C*(A*B-B*A):=by noncomm_ring
theorem lorentz_lorentz_bracket(i j k l:Fin 4):
 lorentzSpin i j*lorentzSpin k l-lorentzSpin k l*lorentzSpin i j=
  metricDelta j k • lorentzSpin i l-metricDelta i k • lorentzSpin j l-
  metricDelta j l • lorentzSpin i k+metricDelta i l • lorentzSpin j k:=by
 -- Rewrite the same second factor in the other product, without changing the first generator.
 have E:lorentzSpin k l=(1/4:ℂ) • (gLower k.castSucc*gLower l.castSucc-gLower l.castSucc*gLower k.castSucc):=rfl
 rw [E,mul_smul_comm,smul_mul_assoc,←smul_sub,deriv_comm,lorentz_gamma_bracket,lorentz_gamma_bracket]
 unfold lorentzSpin
 simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul]
 module
#print axioms lower_pair_forward
#print axioms lower_pair_backward
#print axioms lorentz_gamma_bracket
#print axioms lorentz_lorentz_bracket
end AdS5CFT4.SUSY.IIBSpin.Kosmann
