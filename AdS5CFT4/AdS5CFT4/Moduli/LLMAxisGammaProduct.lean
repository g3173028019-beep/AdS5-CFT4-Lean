import AdS5CFT4.Moduli.LLMAxisGammaMoment
import AdS5CFT4.Moduli.LLMBargmannProbeAffine
/-! Exact joint symmetric radial product tests in the actual
N-body Slater determinant probability. Orthogonal angular characters
leave only equal permutations; independent Gamma radii are symmetrized,
not the original two-dimensional points. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre MeasureTheory Finset
open scoped BigOperators

theorem radial_real_eq(f:ℝ→ℝ):radialReal f=realTest (fun z:ℂ=>f (‖z‖^2)):=rfl

theorem actual_gamma_product{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)
 (f:Fin N→ℝ→ℝ)(hf:∀i,admissible u (radialReal (f i))):
 expect u (fun x=>∏i,radialReal (f i) (x i))=
  (∑p:Perm N,∏i,(gammaMoment (u (p i)) (f i):ℂ))/(N.factorial:ℂ):=by
 unfold expect
 rw [actual_weight_inserted u _ hf]
 congr 1
 apply sum_congr rfl;intro p _
 rw [sum_eq_single p]
 · simp_rw [actual_gamma_diagonal,eps_square,one_mul]
 · intro q _ hq
   have E:∃i:Fin N,q i≠p i:=by
    by_contra h
    push_neg at h
    exact hq (Equiv.ext h)
   obtain ⟨i,hi⟩:=E
   have Z:gram u (radialReal (f i)) (p i) (q i)=0:=
     radial_gram_offdiag hu _ hi.symm
   rw [prod_eq_zero (mem_univ i) Z,mul_zero]
 · simp

theorem actual_iid_radial_tests {N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)
 (f:ℝ→ℝ)(hf:admissible u (radialReal f)):
 expect u (fun x=>∏i,radialReal f (x i))=∏i,(gammaMoment (u i) f:ℂ):=by
 rw [actual_gamma_product hu (fun _=>f) (fun _=>hf)]
 have E(p:Perm N):(∏i,(gammaMoment (u (p i)) f:ℂ))=
    ∏i,(gammaMoment (u i) f:ℂ):=Equiv.prod_comp p (fun i:Fin N=> (gammaMoment (u i) f:ℂ))
 simp_rw [E]
 simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
 exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero N)

theorem actual_radial_variance {n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u)
 (f:ℝ→ℝ)(hf:admissible u (radialReal f))
 (hff:admissible u (radialReal (fun s=>f s^2))):
 variance u (stat (radialReal f))=
  ∑a:Fin (n+2),((gammaMoment (u a) (fun s=>f s^2)-gammaMoment (u a) f^2:ℝ):ℂ):=by
 have E:prodTest (radialReal f) (radialReal f)=radialReal (fun s=>f s^2):=by
  ext z <;>simp [radialReal,radialTest,prodTest,pow_two]
 rw [variance_stat,actual_connected hu hf hf (by rwa [E]),E]
 unfold traceProbe exchange
 simp_rw [actual_gamma_diagonal]
 have X(a:Fin (n+2)):(∑b,gram u (radialReal f) a b*gram u (radialReal f) b a)=
    (gammaMoment (u a) f:ℂ)^2:=by
  rw [sum_eq_single a]
  · rw [actual_gamma_diagonal,pow_two]
  · intro b _ hab
    have Z:gram u (radialReal f) a b=0:=radial_gram_offdiag hu _ hab.symm
    rw [Z,zero_mul]
  · simp
 simp_rw [X,←sum_sub_distrib]
 push_cast
 ring

#print axioms actual_gamma_product
#print axioms actual_iid_radial_tests
#print axioms actual_radial_variance
end AdS5CFT4.Moduli.LLM.Probe
