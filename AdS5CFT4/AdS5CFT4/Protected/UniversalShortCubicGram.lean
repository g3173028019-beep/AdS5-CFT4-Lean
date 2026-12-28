import AdS5CFT4.Protected.Mixed22ppDoubleCrossLiteral

/-! Genuine all-state finite-rank half-BPS cubic with one charge-two
short. The three propagator edges use three independent original
Cartesian complex matrices A,B,W. The short cross-polarization is
2Tr(A₀†B₀), and the two arbitrary same-charge long states see their
distinct two-field sums B+W and A+W. This non-bipartite triangle
has a measured realization and yields exactly 2p times the full
long-state Gram, including off-diagonal zero for orthogonal states.
No single-trace or leading-planar approximation is made. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset MeasureTheory
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj actual_adjoint inner_sum_left)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def triA:Finset (Fin 3):={0,2}
def triB:Finset (Fin 3):={1,2}
def shortCubicL(e:Edge N)(F:P N):PMulti N (Fin 3):=
 slotTag (0:Fin 3) (centerXi e)*multiSpread triB F
def shortCubicR(e:Edge N)(G:P N):PMulti N (Fin 3):=
 slotTag (1:Fin 3) (centerXi e)*multiSpread triA G
def shortCubicPair(e:Edge N)(F G:P N):ℂ:=Gaussian.inner (shortCubicL e F) (shortCubicR e G)
def shortCubic(F G:P N):ℂ:=2*∑e:Edge N,shortCubicPair e F G

lemma tri_overlap(b:Fin 3)(hb:b∈triA)(hc:b∈triB):b=2:=by fin_cases b <;>simp_all [triA,triB]

theorem shortCubicPair_actual(e:Edge N)(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 shortCubicPair e F G=Gaussian.inner (pderiv e F) (pderiv e G):=by
 unfold shortCubicPair shortCubicL shortCubicR centerXi
 rw [slot_creation_adj,slot_lower_product (0:Fin 3) triA (by decide) _ _ _ (fun f=>slotTag_diff 0 1 (by decide) f _),projected_gradient_ground e G hg]
 rw [←inner_conj,slot_creation_adj,slot_lower_spread (1:Fin 3) triB (by decide),projected_gradient_ground e F hf]
 rw [inner_conj,multi_shared_pair triB triA 2 (by decide) (by decide) tri_overlap]

theorem mixed_euler_gram{p:ℕ}(F G:P N)(hf:F.IsHomogeneous p):
 (∑e:Edge N,Gaussian.inner (pderiv e F) (pderiv e G))=(p:ℂ)*Gaussian.inner F G:=by
 have E:(∑e:Edge N,X e*pderiv e F)=(p:P N)*F:=by simpa [nsmul_eq_mul] using hf.sum_X_mul_pderiv
 simp_rw [←actual_adjoint]
 rw [←inner_sum_left,E,show (p:P N)=C (p:ℂ) by simp,inner_scalarL,map_natCast]

theorem short_cubic_fullGram{p:ℕ}(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0)(h:F.IsHomogeneous p):
 shortCubic F G=2*(p:ℂ)*Gaussian.inner F G:=by
 unfold shortCubic
 simp_rw [shortCubicPair_actual _ F G hf hg]
 rw [mixed_euler_gram _ _ h]
 ring

def triCenter(z:Fin 3×Edge N→ℂ)(a:Fin 3):Mat N:=tracelessPart (fun i j=>z (a,(i,j)))
lemma eval_triCenter(a:Fin 3)(e:Edge N)(z:Fin 3×Edge N→ℂ):
 eval z (slotTag a (centerXi e))=triCenter z a e.1 e.2:=by
 rw [eval_slotTag]
 rcases e with ⟨i,j⟩
 exact congrArg (fun A:Mat N=>A i j) (eval_tMat (fun e=>z (a,e)))

def shortCubicValue(z:Fin 3×Edge N→ℂ)(F G:P N)(e:Edge N):ℂ:=
 conj (eval z (shortCubicL e F))*eval z (shortCubicR e G)

theorem shortCubic_sum_read(z:Fin 3×Edge N→ℂ)(F G:P N):
 2*(∑e:Edge N,shortCubicValue z F G e)=
 2*Matrix.trace ((triCenter z 0)ᴴ*triCenter z 1)*conj (eval (fun e=>∑a∈triB,z (a,e)) F)*eval (fun e=>∑a∈triA,z (a,e)) G:=by
 rw [trace_dagger_sum]
 let L:ℂ:=eval (fun e=>∑a∈triB,z (a,e)) F
 let R:ℂ:=eval (fun e=>∑a∈triA,z (a,e)) G
 have E(e:Edge N):shortCubicValue z F G e=(conj (triCenter z 0 e.1 e.2)*triCenter z 1 e.1 e.2)*conj L*R:=by
  unfold shortCubicValue shortCubicL shortCubicR
  simp only [map_mul,eval_triCenter,eval_multiSpread]
  change conj (triCenter z 0 e.1 e.2)*conj L*(triCenter z 1 e.1 e.2*R)=_
  ring
 simp_rw [E,←sum_mul]
 ring

theorem literal_shortCubic(F G:P N):shortCubic F G=
 ∫z:Fin 3×Edge N→ℂ,
 2*Matrix.trace ((triCenter z 0)ᴴ*triCenter z 1)*conj (eval (fun e=>∑a∈triB,z (a,e)) F)*eval (fun e=>∑a∈triA,z (a,e)) G
 ∂Gaussian.ensemble (Fin 3×Edge N):=by
 have H(e:Edge N):shortCubicPair e F G=∫z,shortCubicValue z F G e ∂Gaussian.ensemble (Fin 3×Edge N):=rfl
 have L(e:Edge N):Integrable (fun z:Fin 3×Edge N→ℂ=>shortCubicValue z F G e) (Gaussian.ensemble (Fin 3×Edge N)):=Gaussian.integrable_pair (shortCubicL e F) (shortCubicR e G)
 unfold shortCubic
 simp_rw [H]
 rw [←integral_finsetSum _ (fun e _=>L e),←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with z
 exact shortCubic_sum_read z F G

#print axioms short_cubic_fullGram
#print axioms literal_shortCubic
end AdS5CFT4.Protected.OneBridge
