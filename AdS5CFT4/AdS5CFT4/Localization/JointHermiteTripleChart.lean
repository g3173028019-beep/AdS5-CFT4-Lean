import AdS5CFT4.Localization.JointHermiteChart
/-! The third physical mark is cut from the actual rest of the
previously proved two-coordinate Gaussian chart. Arbitrary genuine
joint three-variable tests have a true product-measure Fubini chart. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace AdS5CFT4.Localization.JointHermite3
open JointHermite

abbrev tripleR:= (ℝ×ℝ)×ℝ
def tripleMeasure:Measure tripleR:=(stdGaussian.prod stdGaussian).prod stdGaussian
instance : IsProbabilityMeasure tripleMeasure:=by unfold tripleMeasure;infer_instance

def join3(n:ℕ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)):(tripleR×cartan n)≃ᵐcartan (n+3):=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ×ℝ)) (cut n l)).trans (join (n+1) j k))

theorem join3_mp(n:ℕ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)):
    MeasurePreserving (join3 n j k l) (tripleMeasure.prod (gaussianCartan n)) (gaussianCartan (n+3)):=by
  exact (join_mp (n+1) j k).comp ((MeasurePreserving.prod (MeasurePreserving.id _)
      (cut_mp n l)).comp (measurePreserving_prodAssoc (stdGaussian.prod stdGaussian) stdGaussian (gaussianCartan n)))

def mark2{n:ℕ}(j:Fin (n+3))(k:Fin (n+2)):Fin (n+3):=j.succAbove k
def mark3{n:ℕ}(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)):Fin (n+3):=j.succAbove (k.succAbove l)
def rest{n:ℕ}(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(i:Fin n):Fin (n+3):=
  j.succAbove (k.succAbove (l.succAbove i))

theorem mk12{n:ℕ}(j:Fin (n+3))(k:Fin (n+2)):j≠mark2 j k:=Fin.ne_succAbove _ _
theorem mk13{n:ℕ}(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)):j≠mark3 j k l:=Fin.ne_succAbove _ _
theorem mk23{n:ℕ}(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)):mark2 j k≠mark3 j k l:=by
  intro H
  exact Fin.ne_succAbove k l (Fin.succAbove_right_inj.mp H)

def marks{n:ℕ}(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)):Fin 3↪Fin (n+3) where
  toFun:=![j,mark2 j k,mark3 j k l]
  inj':=by
    intro a b E
    fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at E ⊢
    all_goals first | rfl | exact False.elim (mk12 j k E) | exact False.elim (mk12 j k E.symm) |
      exact False.elim (mk13 j k l E) | exact False.elim (mk13 j k l E.symm) |
      exact False.elim (mk23 j k l E) | exact False.elim (mk23 j k l E.symm)

theorem rest_outside{n:ℕ}(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(r:Fin n):
    rest j k l r∉Set.range (marks j k l):=by
  rintro ⟨i,H⟩
  fin_cases i
  · exact Fin.succAbove_ne _ _ H.symm
  · exact Fin.succAbove_ne _ _ (Fin.succAbove_right_inj.mp H.symm)
  · exact Fin.succAbove_ne _ _ (Fin.succAbove_right_inj.mp (Fin.succAbove_right_inj.mp H.symm))

theorem rest_cover3{n:ℕ}(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)){i:Fin (n+3)}
    (I:i∉Set.range (marks j k l)):∃r:Fin n,rest j k l r=i:=by
  have A:i≠j:=fun H↦I ⟨0,H.symm⟩
  have B:i≠mark2 j k:=fun H↦I ⟨1,H.symm⟩
  have C:i≠mark3 j k l:=fun H↦I ⟨2,H.symm⟩
  obtain ⟨h,R⟩:=Fin.exists_succAbove_eq A
  have N:h≠k:=fun E↦B (R.symm.trans (congrArg j.succAbove E))
  obtain ⟨v,V⟩:=Fin.exists_succAbove_eq N
  have L:v≠l:=fun E↦C (R.symm.trans (congrArg j.succAbove (V.symm.trans (congrArg k.succAbove E))))
  obtain ⟨r,T⟩:=Fin.exists_succAbove_eq L
  exact ⟨r,by unfold rest;rw [T,V,R]⟩

theorem join3_mark1(n:ℕ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(p:tripleR×cartan n):
    join3 n j k l p j=p.1.1.1:=join_mark1 _ _ _ _
theorem join3_mark2(n:ℕ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(p:tripleR×cartan n):
    join3 n j k l p (mark2 j k)=p.1.1.2:=join_mark2 _ _ _ _
theorem join3_mark3(n:ℕ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(p:tripleR×cartan n):
    join3 n j k l p (mark3 j k l)=p.1.2:=by
  change join (n+1) j k (p.1.1,cut n l (p.1.2,p.2)) (j.succAbove (k.succAbove l))=_
  rw [join_rest]
  exact cut_mark _ _ _ _
theorem join3_rest(n:ℕ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(p:tripleR×cartan n)(i:Fin n):
    join3 n j k l p (rest j k l i)=p.2 i:=by
  change join (n+1) j k (p.1.1,cut n l (p.1.2,p.2)) (j.succAbove (k.succAbove (l.succAbove i)))=_
  rw [join_rest]
  exact cut_rest _ _ _ _ _

def marked{n:ℕ}(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(a:cartan (n+3)):tripleR:=
  ((a j,a (mark2 j k)),a (mark3 j k l))

def markedProduct{N:ℕ}(f:Fin N→ℝ→ℝ)(a:Fin 3→Fin N)(p:tripleR):ℝ:=
  f (a 0) p.1.1*f (a 1) p.1.2*f (a 2) p.2

theorem joined3_value(n:ℕ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(g:tripleR→ℝ)
    (f:Fin (n+3)→ℝ→ℝ)(p:tripleR×cartan n):
    g (marked j k l (join3 n j k l p))*(∏i,f i (join3 n j k l p i))=
      (g p.1*markedProduct f (marks j k l) p.1)*(∏i:Fin n,f (rest j k l i) (p.2 i)):=by
  unfold marked markedProduct
  rw [Fin.prod_univ_succAbove _ j,Fin.prod_univ_succAbove _ k,Fin.prod_univ_succAbove _ l,
    join3_mark1,join3_mark2,join3_mark3]
  simp_rw [show ∀i:Fin n,j.succAbove (k.succAbove (l.succAbove i))=rest j k l i from fun _↦rfl,
    join3_rest]
  rw [show j.succAbove k=mark2 j k by rfl,show j.succAbove (k.succAbove l)=mark3 j k l by rfl,
    join3_mark2,join3_mark3]
  change g p.1*(f j p.1.1.1*(f (mark2 j k) p.1.1.2*
    (f (mark3 j k l) p.1.2*(∏i:Fin n,f (rest j k l i) (p.2 i)))))=
      (g p.1*(f j p.1.1.1*f (mark2 j k) p.1.1.2*f (mark3 j k l) p.1.2))*
        (∏i:Fin n,f (rest j k l i) (p.2 i))
  ring

theorem joined3_integral(n:ℕ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(g:tripleR→ℝ)(f:Fin (n+3)→ℝ→ℝ):
    (∫a:cartan (n+3),g (marked j k l a)*(∏i,f i (a i)) ∂gaussianCartan (n+3))=
      (∫p:tripleR,g p*markedProduct f (marks j k l) p ∂tripleMeasure)*
      (∏i:Fin n,∫z:ℝ,f (rest j k l i) z ∂stdGaussian):=by
  rw [←(join3_mp n j k l).integral_comp' (g:=fun a:cartan (n+3)↦g (marked j k l a)*(∏i,f i (a i)))]
  calc
    _=(∫p:tripleR×cartan n,(g p.1*markedProduct f (marks j k l) p.1)*
        (∏i:Fin n,f (rest j k l i) (p.2 i)) ∂tripleMeasure.prod (gaussianCartan n)):=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (joined3_value n j k l g f)
    _=_:=by
      rw [integral_prod_mul (fun p:tripleR↦g p*markedProduct f (marks j k l) p)
          (fun a:cartan n↦∏i:Fin n,f (rest j k l i) (a i)),
        integral_fin_nat_prod_eq_prod (μ:=fun _:Fin n↦stdGaussian)]

theorem joined3_integrable(n:ℕ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(g:tripleR→ℝ)(f:Fin (n+3)→ℝ→ℝ)
    (H:Integrable (fun p:tripleR↦g p*markedProduct f (marks j k l) p) tripleMeasure)
    (K:∀i:Fin n,Integrable (f (rest j k l i)) stdGaussian):
    Integrable (fun a:cartan (n+3)↦g (marked j k l a)*(∏i,f i (a i))) (gaussianCartan (n+3)):=by
  have J:=H.mul_prod (Integrable.fintype_prod (f:=fun i:Fin n↦f (rest j k l i)) K)
  have E:Integrable (fun p:tripleR×cartan n↦g (marked j k l (join3 n j k l p))*
    (∏i,f i (join3 n j k l p i))) (tripleMeasure.prod (gaussianCartan n)):=by
    exact J.congr (Filter.Eventually.of_forall (fun p↦(joined3_value n j k l g f p).symm))
  exact ((join3_mp n j k l).integrable_comp_emb (join3 n j k l).measurableEmbedding).mp E

#print axioms joined3_integral
#print axioms joined3_integrable
end AdS5CFT4.Localization.JointHermite3
