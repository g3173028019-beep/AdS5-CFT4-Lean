import AdS5CFT4.Perturbative.S4MirrorPolePolynomial
/-! Actual exceptional Q=1 denominator after cancellation of the
double real Baxter factor, with two central and eight shifted
nonreal sites. Unlike the Q>1 formula, no real apparent sites remain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Polynomial Finset
open AdS5CFT4.Perturbative.MirrorPolePeriod
set_option backward.isDefEq.respectTransparency false
abbrev OneLabel:=Sum (Fin 2) (Fin 2×Fin 4)
def oneSite:OneLabel→ℂ:=Sum.elim (centerSite 1)
  (fun x=>shiftedSite 1 (Fin.castLE (by norm_num:2≤4) x.1) x.2)
def oneSites:Finset ℂ:=Finset.univ.image oneSite
theorem one_shiftLayer(j:Fin 2):
    shiftLayer 1 (Fin.castLE (by norm_num:2≤4) j)=if j=0 then 2 else -2:=by
  fin_cases j <;>norm_num [shiftLayer,Fin.castLE]
theorem oneSite_inj:Function.Injective oneSite:=by
  intro p q E
  rcases p with j|⟨a,b⟩ <;> rcases q with k|⟨c,d⟩
  · have T:=congrArg Complex.im E
    change (centerSite 1 j).im=(centerSite 1 k).im at T
    rw [site_center_im,site_center_im] at T
    congr 1
    fin_cases j <;>fin_cases k <;>simp at T ⊢ <;>norm_num at T
  · have T:=congrArg Complex.im E
    change (centerSite 1 j).im=(shiftedSite 1 (Fin.castLE (by norm_num:2≤4) c) d:ℂ).im at T
    rw [site_center_im,site_shift_im,one_shiftLayer] at T
    fin_cases j <;>fin_cases c <;>norm_num at T
  · have T:=congrArg Complex.im E
    change (shiftedSite 1 (Fin.castLE (by norm_num:2≤4) a) b).im=(centerSite 1 k).im at T
    rw [site_center_im,site_shift_im,one_shiftLayer] at T
    fin_cases a <;>fin_cases k <;>norm_num at T
  · change shiftedSite 1 (Fin.castLE (by norm_num:2≤4) a) b=
        shiftedSite 1 (Fin.castLE (by norm_num:2≤4) c) d at E
    have T:=congrArg Complex.im E
    rw [site_shift_im,site_shift_im,one_shiftLayer,one_shiftLayer] at T
    have A:a=c:=by fin_cases a <;>fin_cases c <;>simp at T ⊢ <;>norm_num at T
    subst c
    have B:poleRoot b=poleRoot d:=by unfold shiftedSite at E;linear_combination E/2
    rw [poleRoot_inj B]
theorem one_shift_order(j:Fin 2)(i:Fin 4):
    poleOrder 1 (shiftedSite 1 (Fin.castLE (by norm_num:2≤4) j) i)=1:=by
  have P:shiftedSite 1 (Fin.castLE (by norm_num:2≤4) j) i≠I*(1:ℂ):=by
    intro E
    have T:=congrArg Complex.im E
    rw [site_shift_im,one_shiftLayer] at T
    fin_cases j <;>norm_num at T
  have M:shiftedSite 1 (Fin.castLE (by norm_num:2≤4) j) i≠ -I*(1:ℂ):=by
    intro E
    have T:=congrArg Complex.im E
    rw [site_shift_im,one_shiftLayer] at T
    fin_cases j <;>norm_num at T
  rw [poleOrder]
  simp only [Complex.ofReal_one]
  rw [if_neg (not_or_intro P M)]
theorem one_nonreal:∀p∈oneSites,p.im≠0:=by
  intro p P
  obtain ⟨j,_,rfl⟩:=mem_image.mp P
  rcases j with j|⟨a,b⟩
  · change (centerSite 1 j).im≠0
    rw [site_center_im];fin_cases j <;>norm_num
  · change (shiftedSite 1 (Fin.castLE (by norm_num:2≤4) a) b).im≠0
    rw [site_shift_im,one_shiftLayer];fin_cases a <;>norm_num
theorem one_den_degree:(poleDen oneSites (poleOrder 1)).natDegree=16:=by
  rw [poleDen_degree,oneSites,sum_image (fun a _ b _ E=>oneSite_inj E),Fintype.sum_sum_type]
  simp only [oneSite,Sum.elim_inl,Sum.elim_inr,site_order_center,one_shift_order]
  norm_num
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_den_degree
