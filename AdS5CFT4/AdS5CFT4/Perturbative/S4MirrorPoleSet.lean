import AdS5CFT4.Perturbative.S4MirrorRegularity
import AdS5CFT4.Perturbative.MirrorPolePartialExistence
/-! Actual denominator's distinct non-real pole sites for Q>1. The
quartic central and sixteen simple shifted Baxter sites are distinct
by their imaginary layers and independently proved real roots. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Finset Polynomial
open AdS5CFT4.Perturbative.MirrorPolePeriod
set_option backward.isDefEq.respectTransparency false
def poleRoot(i:Fin 4):ℂ:=![aHi,-aHi,aLo,-aLo] i
def centerSite(Q:ℝ)(j:Fin 2):ℂ:=if j=0 then I*(Q:ℂ) else -I*(Q:ℂ)
def shiftLayer(Q:ℝ)(j:Fin 4):ℝ:=![Q+1,-(Q+1),Q-1,-(Q-1)] j
def shiftedSite(Q:ℝ)(j i:Fin 4):ℂ:=2*poleRoot i+I*(shiftLayer Q j:ℂ)
abbrev PoleLabel:=Sum (Fin 2) (Fin 4×Fin 4)
def poleSite(Q:ℝ):PoleLabel→ℂ:=Sum.elim (centerSite Q) (fun p=>shiftedSite Q p.1 p.2)
def poleSites(Q:ℝ):Finset ℂ:=Finset.univ.image (poleSite Q)
def poleOrder(Q:ℝ)(p:ℂ):ℕ:=if p=I*(Q:ℂ) ∨ p= -I*(Q:ℂ) then 4 else 1

theorem poleRoot_im(i:Fin 4):(poleRoot i).im=0:=by fin_cases i <;>simp [poleRoot]
theorem poleRoot_inj:Function.Injective poleRoot:=by
  intro i j E
  have A:=congrArg Complex.re E
  have P:=hiLo_pos.1
  have L:=hiLo_pos.2
  fin_cases i <;>fin_cases j <;>simp [poleRoot] at A ⊢ <;>linarith
theorem site_center_im(Q:ℝ)(j:Fin 2):(centerSite Q j).im=if j=0 then Q else -Q:=by
  fin_cases j <;>simp [centerSite,Complex.mul_im,Complex.neg_im]
theorem site_shift_im(Q:ℝ)(j i:Fin 4):(shiftedSite Q j i).im=shiftLayer Q j:=by
  simp [shiftedSite,Complex.add_im,Complex.mul_im,poleRoot_im]
theorem shift_layer_inj {Q:ℝ}(H:1<Q):Function.Injective (shiftLayer Q):=by
  intro i j E
  fin_cases i <;>fin_cases j <;>simp [shiftLayer] at E ⊢ <;>linarith
theorem center_site_inj {Q:ℝ}(H:1<Q):Function.Injective (centerSite Q):=by
  intro i j E
  have T:=congrArg Complex.im E
  rw [site_center_im,site_center_im] at T
  fin_cases i <;>fin_cases j <;>simp at T ⊢ <;>linarith
theorem center_shift_ne {Q:ℝ}(H:1<Q)(j:Fin 2)(k i:Fin 4):centerSite Q j≠shiftedSite Q k i:=by
  intro E
  have T:=congrArg Complex.im E
  rw [site_center_im,site_shift_im] at T
  fin_cases j <;>fin_cases k <;>simp [shiftLayer] at T <;>linarith
theorem poleSite_inj {Q:ℝ}(H:1<Q):Function.Injective (poleSite Q):=by
  intro p q E
  rcases p with j|⟨a,b⟩ <;> rcases q with k|⟨c,d⟩
  · exact congrArg Sum.inl (center_site_inj H E)
  · exact (center_shift_ne H _ _ _ E).elim
  · exact (center_shift_ne H _ _ _ E.symm).elim
  · have T:=congrArg Complex.im E
    change (shiftedSite Q a b).im=(shiftedSite Q c d).im at T
    rw [site_shift_im,site_shift_im] at T
    have A:=shift_layer_inj H T
    subst c
    have B:poleRoot b=poleRoot d:=by
      change shiftedSite Q a b=shiftedSite Q a d at E
      unfold shiftedSite at E
      linear_combination E/2
    rw [poleRoot_inj B]

theorem site_order_center(Q:ℝ)(j:Fin 2):poleOrder Q (centerSite Q j)=4:=by
  fin_cases j <;>simp [poleOrder,centerSite]
theorem site_order_shift {Q:ℝ}(H:1<Q)(j i:Fin 4):poleOrder Q (shiftedSite Q j i)=1:=by
  have P:shiftedSite Q j i≠I*(Q:ℂ):=by
    intro E;apply center_shift_ne H 0 j i
    simpa [centerSite] using E.symm
  have M:shiftedSite Q j i≠ -I*(Q:ℂ):=by
    intro E;apply center_shift_ne H 1 j i
    simpa [centerSite] using E.symm
  rw [poleOrder,if_neg (not_or_intro P M)]
theorem physical_site_nonreal {Q:ℝ}(H:1<Q):∀p∈poleSites Q,p.im≠0:=by
  intro p P
  obtain ⟨j,_,rfl⟩:=mem_image.mp P
  rcases j with j|⟨a,b⟩
  · change (centerSite Q j).im≠0
    rw [site_center_im];fin_cases j <;>simp <;>linarith
  · change (shiftedSite Q a b).im≠0
    rw [site_shift_im];fin_cases a <;>simp [shiftLayer] <;>linarith
theorem poleDen_physical_degree {Q:ℝ}(H:1<Q):
    (poleDen (poleSites Q) (poleOrder Q)).natDegree=24:=by
  rw [poleDen_degree,poleSites,sum_image (fun a _ b _ E=>poleSite_inj H E),Fintype.sum_sum_type]
  simp only [poleSite,Sum.elim_inl,Sum.elim_inr,site_order_center,site_order_shift H]
  norm_num
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.poleSite_inj
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.poleDen_physical_degree
