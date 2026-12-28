import AdS5CFT4.Moduli.LocalizedTTConstraint
/-! Actual covariant two-derivative radial mixed component of h.
For the r-r mixed entry, the first covariant derivative is the scalar
radial derivative of B; the connection contributions to that same entry
cancel identically at all angular positions. Thus its angular partial
derivatives are zero without dropping any S³ intrinsic metric jets.
The remaining connection terms in the second derivative are retained. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Localized Localized.Ix
open scoped BigOperators

/-- A structural cancellation, valid at every point for radial diagonal h:
∇ₖ hʳᵣ=∂ₖ B, independently of the metric connection. -/
def arbitraryMixedCovEntry(A B C:ℝ)(P:Idx→Idx→Idx→ℝ)
    (k i j:Idx)(entryDerivative:ℝ):ℝ:=
  entryDerivative+sumIx (fun p=>P i k p*mixedTensor A B C p j-
    P p k j*mixedTensor A B C i p)
theorem rr_connection_cancel(A B C:ℝ)(P:Idx→Idx→Idx→ℝ)(k:Idx)(d:ℝ):
    arbitraryMixedCovEntry A B C P k r r d=d:=by
  simp [arbitraryMixedCovEntry,sumIx,mixedTensor,component]
theorem rr_first_cov(F A B C:ℝ→ℝ)(u:ℝ)(k:Idx):
    mixedCov F A B C u k r r=if k=r then deriv B u else 0:=by
  change arbitraryMixedCovEntry (A u) (B u) (C u) (diagConnection F u) k r r
    (partialR k (fun t=>mixedField A B C t r r) u)=_
  rw [rr_connection_cancel]
  simp [partialR,mixedField,mixedTensor,component]
theorem rr_first_radial_jet {F A B C:ℝ→ℝ}{u b'':ℝ}
    (db2:HasDerivAt (deriv B) b'' u)(k:Idx):
    HasDerivAt (fun t=>mixedCov F A B C t k r r) (if k=r then b'' else 0) u:=by
  have h:(fun t=>mixedCov F A B C t k r r)=(fun t=>if k=r then deriv B t else 0):=
    funext (fun t=>rr_first_cov F A B C t k)
  rw [h]
  by_cases e:k=r
  · simpa [e] using db2
  · simpa [e] using (hasDerivAt_const u (0:ℝ))

/-- ∇ₗ(∇ₖ h)ʳᵣ, including the extra connection on the lower κ
index of the first covariant derivative. Angular derivatives of the
first radial-radial entry vanish by the structural cancellation above. -/
def rrSecondCov(F A B C:ℝ→ℝ)(u:ℝ)(l k:Idx):ℝ:=
  partialR l (fun t=>mixedCov F A B C t k r r) u+
  sumIx (fun p=>
     diagConnection F u r l p*mixedCov F A B C u k p r-
     diagConnection F u p l r*mixedCov F A B C u k r p-
     diagConnection F u p l k*mixedCov F A B C u p r r)
def rrRough(F A B C:ℝ→ℝ)(u:ℝ):ℝ:=
  sumIx (fun l=>sumIx (fun k=>diagInverse u (F u) l k*rrSecondCov F A B C u l k))
theorem rr_contraction_diag(F A B C:ℝ→ℝ)(u:ℝ):
    rrRough F A B C u=rrSecondCov F A B C u v v/(F u)+
      F u*rrSecondCov F A B C u r r+
      (∑i:Fin 3,rrSecondCov F A B C u (a i) (a i))/u^2:=by
  unfold rrRough
  simp [sumIx,diagInverse,δ,ite_div,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.sum_div,div_eq_mul_inv]
  rw [←Finset.mul_sum]
  ring

theorem rr_second_rows {F A B C:ℝ→ℝ}{u f' a' b' c' b'':ℝ}
    (up:0<u)(fp:0<F u)(dF:HasDerivAt F f' u)
    (dA:HasDerivAt A a' u)(dB:HasDerivAt B b' u)(dC:HasDerivAt C c' u)
    (db2:HasDerivAt (deriv B) b'' u):
    rrSecondCov F A B C u v v=-(f')^2/2*(B u-A u)+F u*f'/2*b'∧
    rrSecondCov F A B C u r r=b''+f'/(2*F u)*b'∧
    ∀i:Fin 3,rrSecondCov F A B C u (a i) (a i) =
      -2*F u*(B u-C u)+F u*u*b':=by
  have curv(k:Idx):deriv (fun t=>mixedCov F A B C t k r r) u=
      if k=r then b'' else 0:=(rr_first_radial_jet (F:=F) (A:=A) (C:=C) db2 k).deriv
  refine ⟨?_,?_,fun i=>?_⟩
  all_goals unfold rrSecondCov partialR
  all_goals simp only [curv,diag_actual_connection up fp dF,mixedCov_components up fp dF dA dB dC]
  all_goals simp [sumIx,diagSymbols,mixedTensor,component,δ,ite_div,ite_mul,mul_ite,
    Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals field_simp [up.ne',fp.ne'] <;>ring

theorem actual_rr_rough {F A B C:ℝ→ℝ}{u f' a' b' c' b'':ℝ}
    (up:0<u)(fp:0<F u)(dF:HasDerivAt F f' u)
    (dA:HasDerivAt A a' u)(dB:HasDerivAt B b' u)(dC:HasDerivAt C c' u)
    (db2:HasDerivAt (deriv B) b'' u):
    rrRough F A B C u=
      F u*b''+(f'+3*F u/u)*b'-(f')^2/(2*F u)*(B u-A u)-
      6*F u/u^2*(B u-C u):=by
  obtain ⟨vrow,rrow,arow⟩:=rr_second_rows up fp dF dA dB dC db2
  rw [rr_contraction_diag,vrow,rrow]
  simp only [arow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [fp.ne',up.ne'];ring
#print axioms rr_connection_cancel
#print axioms actual_rr_rough
end AdS5CFT4.Moduli.Localized.GL
