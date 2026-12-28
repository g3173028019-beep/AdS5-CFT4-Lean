import AdS5CFT4.Localization.MixedColorTraceForm
/-! # Actual polarization diagonal returns the original trace word
The symmetrization used in the color contraction does not alter the
diagonal polynomial. In particular the two quadratic factors are the
same radial charge-four trace word as in the sphere normalization.
-/
noncomputable section
open Complex Finset Matrix
namespace AdS5CFT4.Localization.MixedColor

theorem sym_diagonal{N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι](R:RawForm N ι)(X:M N):
    (symmetrized R).read (fun _↦X)=R.read (fun _↦X):=by
  change symAverage R (fun _↦X)=_
  simp only [symAverage_apply,Function.comp_def,sum_const,nsmul_eq_mul,card_univ]
  have H:(Fintype.card (Equiv.Perm ι):ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp [H]

theorem trace_tensor_diagonal{N:ℕ}(p:ℕ)(X:M N):
    rawTraceTensor N p (fun _↦X)=((centerFree N X)^p).trace:=by
  simp [rawTraceTensor,MultilinearMap.mkPiAlgebraFin_apply_const]

theorem singleTrace_diagonal{N:ℕ}(N0:0<N)(p:ℕ)(X:M N):
    (singleTrace N0 p).read (fun _↦X)=((centerFree N X)^p).trace:=by
  rw [singleTrace,sym_diagonal]
  exact trace_tensor_diagonal p X

theorem doubleTrace_diagonal{N:ℕ}(N0:0<N)(p q:ℕ)(X:M N):
    (doubleTrace N0 p q).read (fun _↦X)=((centerFree N X)^p).trace*((centerFree N X)^q).trace:=by
  rw [doubleTrace,sym_diagonal]
  change disjointTensor (rawTrace N0 p) (rawTrace N0 q) (fun _↦X)=_
  rw [disjoint_apply]
  change rawTraceTensor N p (fun _↦X)*rawTraceTensor N q (fun _↦X)=_
  rw [trace_tensor_diagonal,trace_tensor_diagonal]

#print axioms doubleTrace_diagonal
end AdS5CFT4.Localization.MixedColor
