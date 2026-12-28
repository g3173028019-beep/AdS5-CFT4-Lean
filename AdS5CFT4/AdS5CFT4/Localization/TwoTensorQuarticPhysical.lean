import AdS5CFT4.Localization.TwoTensorQuarticNetwork
/-! Mixed matrix-unit contraction becomes the physical trace-dual SU(N)
generator contraction because the adjoint tensor annihilates the center.
The fundamental and pair insertions need not annihilate the center
individually, and the replacement is not an assumed SU/U equality. -/
noncomputable section
open Matrix Finset
namespace AdS5CFT4.Localization.TwoTensorRep
open AdS5CFT4.Perturbative.QuarticAdjoint
variable {N:ℕ}
abbrev ColorForm(N:ℕ):=MultilinearMap (RingHom.id ℂ) (fun _ : Slot=>M N) ℂ

theorem generic_unit_expansion (X:ColorForm N)(A:Slot→M N):
    X A=∑ i:Color N,∑ j:Color N,(∏ k,A k (i k) (j k))*colorTensor X i j:=by
  calc X A=X (fun k↦∑p:Fin N×Fin N,A k p.1 p.2 • unit p.1 p.2):=by simp_rw [unit_resolution]
       _=∑ r:Slot→Fin N×Fin N,X (fun k↦A k (r k).1 (r k).2 • unit (r k).1 (r k).2):=X.map_sum _
       _=∑ r:Slot→Fin N×Fin N,(∏k,A k (r k).1 (r k).2)*X (fun k↦unit (r k).1 (r k).2):=by
          apply sum_congr rfl;intro r _;rw [X.map_smul_univ];rfl
       _=∑p:Color N×Color N,(∏k,A k (p.1 k) (p.2 k))*colorTensor X p.1 p.2:=
            Fintype.sum_equiv (unpackColors N) _ _ (fun _↦rfl)
       _=_:=Fintype.sum_prod_type _
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def genMixed(B:TraceBasis N ι)(X:ColorForm N):ℂ:=∑a:Slot→ι,genD B a*X (fun k↦B.T (a k))
theorem mixed_dual (B:TraceBasis N ι)(X:ColorForm N)(a:Slot→ι):
    (∑i:Color N,∑j:Color N,(∏k,2*B.T (a k) (j k) (i k))*colorTensor X j i)=16*X (fun k↦B.T (a k)):=by
  rw [sum_comm]
  have E:=generic_unit_expansion X (fun k↦(2:ℂ) • B.T (a k))
  simp only [Matrix.smul_apply,smul_eq_mul] at E
  rw [←E,X.map_smul_univ]
  norm_num
theorem physical_mixed(h:0<N)(B:TraceBasis N ι)(X:ColorForm N):
    pairing (colorTensor X) colorD=16*genMixed B X:=by
  unfold pairing genMixed
  rw [sum_comm]
  calc
    (∑ j:Color N,∑ i:Color N,colorTensor X i j*colorD j i)=
      ∑ j:Color N,∑i:Color N,∑a:Slot→ι,
        (∏k,2*B.T (a k) (i k) (j k))*genD B a*colorTensor X i j:=by
      apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro i _
      rw [unit_basis_expansion h B,mul_comm,Finset.sum_mul]
    _=∑j:Color N,∑a:Slot→ι,∑i:Color N,(∏k,2*B.T (a k) (i k) (j k))*genD B a*colorTensor X i j:=by
      apply sum_congr rfl;intro j _;rw [sum_comm]
    _=∑a:Slot→ι,∑j:Color N,∑i:Color N,genD B a*((∏k,2*B.T (a k) (i k) (j k))*colorTensor X i j):=by
      rw [sum_comm]
      apply sum_congr rfl;intro a _
      apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro i _
      ring
    _=_:=by
      rw [mul_sum]
      apply sum_congr rfl;intro a _
      simp_rw [←mul_sum]
      rw [mixed_dual]
      ring

theorem fund_adjoint_exact (h:0<N)(B:TraceBasis N ι):
    genMixed B (Fmap N)=(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2+6)/48:=by
  have H:=physical_mixed h B (Fmap N)
  calc _=(pairing (colorTensor (Fmap N)) colorD)/16:=by rw [H];ring
       _=_:=by rw [FA_units];ring

theorem pair_adjoint_exact (h:0<N)(B:TraceBasis N ι):
    genMixed B (Qmap N)=(5/24:ℂ)*(N:ℂ)^2*((N:ℂ)^2-1):=by
  have H:=physical_mixed h B (Qmap N)
  calc _=(pairing (colorTensor (Qmap N)) colorD)/16:=by rw [H];ring
       _=_:=by rw [QA_units];ring

theorem Fmap_apply (X:Slot→M N):(Fmap N) X=fund4 (X 0) (X 1) (X 2) (X 3):=rfl
theorem Qmap_apply (X:Slot→M N):(Qmap N) X=pair4 (X 0) (X 1) (X 2) (X 3):=rfl
theorem rep_readout_alg (a e f q n:ℂ):a*((n+8*e)*f+3*q)=(n+8*e)*(a*f)+3*(a*q):=by ring
def genRepAdj (B:TraceBasis N ι)(e:ℂ):ℂ:=
  ∑a:Slot→ι,genD B a*rep4 e (B.T (a 0)) (B.T (a 1)) (B.T (a 2)) (B.T (a 3))

theorem actual_rep_adjoint (h:0<N)(B:TraceBasis N ι)(e:ℂ):
    genRepAdj B e=(N:ℂ)*((N:ℂ)^2-1)*(((N:ℂ)+8*e)*((N:ℂ)^2+6)+30*N)/48:=by
  have E:genRepAdj B e=((N:ℂ)+8*e)*genMixed B (Fmap N)+3*genMixed B (Qmap N):=by
    unfold genRepAdj genMixed
    simp_rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro a _
    rw [actual_rep4 _ _ _ _ _ (B.traceless _) (B.traceless _) (B.traceless _) (B.traceless _)]
    rw [Fmap_apply,Qmap_apply]
    exact rep_readout_alg _ _ _ _ _
  rw [E,fund_adjoint_exact h B,pair_adjoint_exact h B]
  ring
#print axioms actual_rep_adjoint
end AdS5CFT4.Localization.TwoTensorRep
