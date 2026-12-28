import AdS5CFT4.Localization.HermiteKernel
/-! # Literal two-coordinate product chart of the Hermite Gaussian measure
For rank m+2, split ANY two distinct marked coordinates from the
remaining m by genuine measure-preserving measurable equivalences.
This provides actual joint Fubini for arbitrary two-variable tests,
not only separable source exponentials.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace AdS5CFT4.Localization.JointHermite

def cut(n:ℕ)(j:Fin (n+1)):ℝ×cartan n≃ᵐcartan (n+1):=
  (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)↦ℝ) j).symm
theorem cut_mp(n:ℕ)(j:Fin (n+1)):MeasurePreserving (cut n j)
    (stdGaussian.prod (gaussianCartan n)) (gaussianCartan (n+1)):=
  (measurePreserving_piFinSuccAbove (fun _:Fin (n+1)↦stdGaussian) j).symm
theorem cut_mark(n:ℕ)(j:Fin (n+1))(x:ℝ)(v:cartan n):cut n j (x,v) j=x:=by
  simp [cut,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
theorem cut_rest(n:ℕ)(j:Fin (n+1))(x:ℝ)(v:cartan n)(i:Fin n):
    cut n j (x,v) (j.succAbove i)=v i:=by
  simp [cut,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

def join(n:ℕ)(j:Fin (n+2))(l:Fin (n+1)):((ℝ×ℝ)×cartan n)≃ᵐ cartan (n+2):=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (cut n l)).trans (cut (n+1) j))
theorem join_mp(n:ℕ)(j:Fin (n+2))(l:Fin (n+1)):MeasurePreserving (join n j l)
    ((stdGaussian.prod stdGaussian).prod (gaussianCartan n)) (gaussianCartan (n+2)):=by
  exact (cut_mp (n+1) j).comp
    ((MeasurePreserving.prod (MeasurePreserving.id stdGaussian) (cut_mp n l)).comp
      (measurePreserving_prodAssoc stdGaussian stdGaussian (gaussianCartan n)))
theorem join_mark1(n:ℕ)(j:Fin (n+2))(l:Fin (n+1))(p:(ℝ×ℝ)×cartan n):
    join n j l p j=p.1.1:=cut_mark _ _ _ _
theorem join_mark2(n:ℕ)(j:Fin (n+2))(l:Fin (n+1))(p:(ℝ×ℝ)×cartan n):
    join n j l p (j.succAbove l)=p.1.2:=by
  change cut (n+1) j (p.1.1,cut n l (p.1.2,p.2)) (j.succAbove l)=_
  rw [cut_rest,cut_mark]
theorem join_rest(n:ℕ)(j:Fin (n+2))(l:Fin (n+1))(p:(ℝ×ℝ)×cartan n)(i:Fin n):
    join n j l p (j.succAbove (l.succAbove i))=p.2 i:=by
  change cut (n+1) j (p.1.1,cut n l (p.1.2,p.2)) (j.succAbove (l.succAbove i))=_
  rw [cut_rest,cut_rest]
theorem rest_cover{n:ℕ}{j k:Fin (n+2)}{l:Fin (n+1)}(E:j.succAbove l=k)
    {i:Fin (n+2)}(J:i≠j)(K:i≠k):∃r:Fin n,j.succAbove (l.succAbove r)=i:=by
  obtain ⟨h,R⟩:=Fin.exists_succAbove_eq J
  have N:h≠l:=fun H↦K ((R.symm.trans (congrArg j.succAbove H)).trans E)
  obtain ⟨r,S⟩:=Fin.exists_succAbove_eq N
  exact ⟨r,by rw [S,R]⟩

theorem joined_value(n:ℕ)(j:Fin (n+2))(l:Fin (n+1))(g:ℝ×ℝ→ℝ)(f:Fin (n+2)→ℝ→ℝ)
    (p:(ℝ×ℝ)×cartan n):
    g ((join n j l p) j,(join n j l p) (j.succAbove l))*(∏i,f i (join n j l p i))=
      (g p.1*f j p.1.1*f (j.succAbove l) p.1.2)*(∏i:Fin n,f (j.succAbove (l.succAbove i)) (p.2 i)):=by
  rw [Fin.prod_univ_succAbove _ j,Fin.prod_univ_succAbove _ l,join_mark1,join_mark2]
  simp_rw [join_rest n j l p]
  ring

/-- Genuine two-marked joint test times arbitrary unmarked one-body factors. -/
theorem joined_integral(n:ℕ)(j:Fin (n+2))(l:Fin (n+1))(g:ℝ×ℝ→ℝ)(f:Fin (n+2)→ℝ→ℝ):
    (∫x:cartan (n+2),g (x j,x (j.succAbove l))*∏i,f i (x i) ∂gaussianCartan (n+2))=
      (∫p:ℝ×ℝ,g p*f j p.1*f (j.succAbove l) p.2 ∂stdGaussian.prod stdGaussian)*
      (∏i:Fin n,∫z,f (j.succAbove (l.succAbove i)) z ∂stdGaussian):=by
  rw [←(join_mp n j l).integral_comp' (g:=fun x:cartan (n+2)↦g (x j,x (j.succAbove l))*∏i,f i (x i))]
  calc
    _=(∫p:(ℝ×ℝ)×cartan n,(g p.1*f j p.1.1*f (j.succAbove l) p.1.2)*(
        ∏i:Fin n,f (j.succAbove (l.succAbove i)) (p.2 i))
        ∂(stdGaussian.prod stdGaussian).prod (gaussianCartan n)):=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (joined_value n j l g f)
    _=_:=by
      rw [integral_prod_mul (fun p:ℝ×ℝ↦g p*f j p.1*f (j.succAbove l) p.2)
        (fun v:cartan n↦∏i:Fin n,f (j.succAbove (l.succAbove i)) (v i)),
        integral_fin_nat_prod_eq_prod (μ:=fun _:Fin n↦stdGaussian)]

theorem joined_integrable(n:ℕ)(j:Fin (n+2))(l:Fin (n+1))(g:ℝ×ℝ→ℝ)(f:Fin (n+2)→ℝ→ℝ)
    (H:Integrable (fun p:ℝ×ℝ↦g p*f j p.1*f (j.succAbove l) p.2) (stdGaussian.prod stdGaussian))
    (K:∀i:Fin n,Integrable (f (j.succAbove (l.succAbove i))) stdGaussian):
    Integrable (fun x:cartan (n+2)↦g (x j,x (j.succAbove l))*∏i,f i (x i)) (gaussianCartan (n+2)):=by
  have J:Integrable (fun p:(ℝ×ℝ)×cartan n↦
      (g p.1*f j p.1.1*f (j.succAbove l) p.1.2)*(
        ∏i:Fin n,f (j.succAbove (l.succAbove i)) (p.2 i)))
      ((stdGaussian.prod stdGaussian).prod (gaussianCartan n)):=
    H.mul_prod (Integrable.fintype_prod (f:=fun i:Fin n↦f (j.succAbove (l.succAbove i))) K)
  have E:Integrable (fun p:(ℝ×ℝ)×cartan n↦
      g ((join n j l p) j,(join n j l p) (j.succAbove l))*∏i,f i (join n j l p i))
      ((stdGaussian.prod stdGaussian).prod (gaussianCartan n)):=by
    apply J.congr
    exact Filter.Eventually.of_forall (fun p↦(joined_value n j l g f p).symm)
  exact ((join_mp n j l).integrable_comp_emb (join n j l).measurableEmbedding).mp E
#print axioms join_mp
#print axioms joined_integral
#print axioms joined_integrable
end AdS5CFT4.Localization.JointHermite
