import AdS5CFT4.Perturbative.TwoFlavorWick
import AdS5CFT4.Protected.GauginoMarkedPlanar
import AdS5CFT4.Protected.TwoFormFreeColor
/-! Arbitrary fixed-charge free single trace with one marked field
strength and k ordinary scalars. Reuse the independent exact
finite-colour two-species Gaussian, and the proven statement that
commuting with a single cycle and fixing site zero forces identity.
This is the actual leading colour norm of Tr(F Z^k), not the
coefficient of an unspecified interacting protected operator. -/
noncomputable section
namespace AdS5CFT4.Protected.TwoFormFree.Marked
open AdS5CFT4.Protected ColorLoops
open AdS5CFT4.Perturbative.TwoFlavorWick
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (EdgeColor)
open Finset Filter Complex MvPolynomial Equiv
open scoped Classical BigOperators Topology ComplexConjugate
def marker(n:ℕ):Fin (n+2)→Bool:=fun i=>decide (i=0)
def actualGram(N n:ℕ):ℂ:=Gaussian.inner
 (operator (N:=N) (marker n) (finRotate (n+2))) (operator (marker n) (finRotate (n+2)))
lemma align_unique(n:ℕ)(p:TraceType (n+2)):
 marker n∘p=marker n ∧ loopPerm (finRotate (n+2)) (finRotate (n+2)) p=1↔p=1:=by
 constructor
 · rintro ⟨H,L⟩
   have E:=congrFun H (0:Fin (n+2))
   have H0:p 0=0:=by simpa [marker] using E
   exact Gaugino.ThreeSpecies.commute_fixed_zero p ((Planar.loop_one _ _ _).mp L) H0
 · rintro rfl;simp [loopPerm]
private theorem power_ratio(c d:ℕ)(h:c≤d):
 Tendsto (fun N:ℕ=>(N:ℂ)^c/(N:ℂ)^d) atTop (𝓝 (if c=d then 1 else 0)):=by
 by_cases he:c=d
 · subst d;rw [if_pos rfl]
   apply tendsto_const_nhds.congr'
   filter_upwards [eventually_ge_atTop 1] with N hN
   symm;exact div_self (pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega)))
 · rw [if_neg he]
   have hk:d-c≠0:=by omega
   have step:=(tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow (d-c)
   apply (show Tendsto (fun N:ℕ=>((N:ℂ)⁻¹)^(d-c)) atTop (𝓝 0) by simpa [hk] using step).congr'
   filter_upwards [eventually_ge_atTop 1] with N hN
   have hz:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
   rw [inv_pow,eq_div_iff (pow_ne_zero _ hz),show d=d-c+c by omega]
   simp [pow_add,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hz)]
theorem exact_planar_marker(n:ℕ):Tendsto (fun N:ℕ=>actualGram N n/(N:ℂ)^(n+2)) atTop (𝓝 1):=by
 have H(p:TraceType (n+2)):
  Tendsto (fun N:ℕ=>(if marker n∘p=marker n then (N:ℂ)^cycles (loopPerm (finRotate (n+2)) (finRotate (n+2)) p) else 0)/(N:ℂ)^(n+2)) atTop
    (𝓝 (if marker n∘p=marker n ∧ loopPerm (finRotate (n+2)) (finRotate (n+2)) p=1 then 1 else 0)):=by
   by_cases E:marker n∘p=marker n
   · simpa [E,Planar.maximal_loops] using power_ratio (cycles (loopPerm (finRotate (n+2)) (finRotate (n+2)) p)) (n+2) (Planar.cycles_le _)
   · simpa [E] using (tendsto_const_nhds:Tendsto (fun N:ℕ=>(0:ℂ)) atTop (𝓝 0))
 have L:=tendsto_finsetSum (univ:Finset (TraceType (n+2))) (fun p _=>H p)
 simpa [actualGram,measured_two_flavor,Finset.sum_div,align_unique] using L
/-- A physical covariance transfer on the original two blocks.
The independent F and scalar modes may have distinct complex
cross covariances. Off-diagonal auxiliary variables do not enter. -/
def scaleBlock(N:ℕ)(F Z:ℂ)(X:EdgeColor (N+N)→ℂ):EdgeColor (N+N)→ℂ:=
 fun e=>if ∃i:Fin N,tag true i=e.1 then F*X e else Z*X e
lemma scale_painted{N:ℕ}(F Z:ℂ)(X:EdgeColor (N+N)→ℂ)(s:Bool)(e:EdgeColor N):
 scaleBlock N F Z X (painted s e)=(if s then F else Z)*X (painted s e):=by
 unfold scaleBlock painted
 cases s
 · have H:¬∃i:Fin N,tag true i=tag false e.1:=by rintro ⟨i,E⟩; have A:=(tag_eq true false i e.1).mp E;simp at A
   simp [H]
 · have H:∃i:Fin N,tag true i=tag true e.1:=⟨e.1,rfl⟩
   simp [H]
lemma scale_word{N n:ℕ}(F Z:ℂ)(X:EdgeColor (N+N)→ℂ)(u:Coloring N (n+2)):
 (∏i:Fin (n+2),scaleBlock N F Z X (tagged (marker n) (finRotate (n+2)) u i))=
 (F*Z^(n+1))*(∏i:Fin (n+2),X (tagged (marker n) (finRotate (n+2)) u i)):=by
 unfold tagged
 simp_rw [scale_painted,prod_mul_distrib]
 congr 1
 rw [Fin.prod_univ_succ]
 simp [marker,Fin.prod_const]
/-- Measured polynomial transfer: exactly one F-propagator and k
scalar propagators multiply the original finite colour operator. -/
theorem actual_operator_transfer(N n:ℕ)(F Z:ℂ)(X:EdgeColor (N+N)→ℂ):
 eval (scaleBlock N F Z X) (operator (N:=N) (marker n) (finRotate (n+2)))=
 (F*Z^(n+1))*eval X (operator (N:=N) (marker n) (finRotate (n+2))):=by
 unfold operator
 simp_rw [map_sum,map_prod,eval_X,scale_word]
 rw [mul_sum]
end AdS5CFT4.Protected.TwoFormFree.Marked
#print axioms AdS5CFT4.Protected.TwoFormFree.Marked.exact_planar_marker
#print axioms AdS5CFT4.Protected.TwoFormFree.Marked.actual_operator_transfer
