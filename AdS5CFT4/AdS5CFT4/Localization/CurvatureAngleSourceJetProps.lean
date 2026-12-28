import AdS5CFT4.Localization.CurvatureAngleSourceJets
import AdS5CFT4.Localization.CurvatureAngleTorus
/-! True joint coupling-continuity and half-period parity of
the entire angular jet, assembled from the measured ratios,
actual finite-part kernel and original nine structures. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (w_real w jac z)
open AdS5CFT4.Localization.CurvatureTiltKernel (regularK regularK_even regularK_cont)

attribute [local irreducible] nq0 nq1 nq2

lemma jRX_cont:JointContinuous jRX:=nqJet_cont qS qS_cont
lemma jRY_cont:JointContinuous jRY:=by
  have H:Continuous (fun p:ℝ×Point=>(p.1,swapped p.2)):=continuous_fst.prodMk
    (swapped_cont.comp continuous_snd)
  have A:Continuous (fun p:ℝ×Point=>nq0 p.1 qS (swapped p.2)):=(nq0_cont qS qS_cont).comp H
  have B:Continuous (fun p:ℝ×Point=>nq1 p.1 qS (swapped p.2)):=(nq1_cont qS qS_cont).comp H
  have C:Continuous (fun p:ℝ×Point=>nq2 p.1 qS (swapped p.2)):=(nq2_cont qS qS_cont).comp H
  exact ⟨A,B,C⟩
lemma jRho_cont:JointContinuous jRho:=nqJet_cont qB qB_cont
lemma eJet_cont(v:Point→ℂ)(C:Continuous v):JointContinuous (fun _=>expFJ v):=
  ⟨continuous_const,C.comp continuous_snd,((C.pow 2).div_const 2).comp continuous_snd⟩

lemma jPlus_cont:JointContinuous jPlus:=
  fj_add_cont (fj_add_cont (fj_add_cont (fj_add_cont
    (fj_scale_cont (fj_mul_cont (fj_mul_cont (fj_mul_cont (fj_const_cont _ angBoth_cont) jRY_cont) jRY_cont) (eJet_cont _ angL1_cont)) _)
    (fj_scale_cont (fj_mul_cont (fj_mul_cont (fj_mul_cont (fj_const_cont _ angBoth_cont) jRX_cont) jRY_cont) (eJet_cont _ angL2_cont)) _))
    (fj_scale_cont (fj_mul_cont (fj_mul_cont (fj_const_cont _ angLeft_cont) jRY_cont) (eJet_cont _ angL1_cont)) _))
    (fj_scale_cont (fj_mul_cont (fj_mul_cont (fj_const_cont _ angRight_cont) jRY_cont) (eJet_cont _ angL1_cont)) _))
    (fj_mul_cont (fj_mul_cont (fj_mul_cont (fj_mul_cont (fj_const_cont _ angRight_cont) jRho_cont) jRY_cont) jRY_cont)
      (eJet_cont _ angL1_cont))
lemma jMinus_cont:JointContinuous jMinus:=
  fj_mul_cont (fj_mul_cont (fj_mul_cont (fj_mul_cont (fj_const_cont _ angRight_cont) jRho_cont) jRX_cont) jRX_cont)
    (eJet_cont _ angLm_cont)
lemma jZero_cont:JointContinuous jZero:=
  fj_add_cont (fj_add_cont
    (fj_scale_cont (fj_mul_cont (fj_mul_cont (fj_const_cont _ angBoth_cont) jRX_cont) jRY_cont) _)
    (fj_scale_cont (fj_mul_cont (fj_const_cont _ angXRight_cont) jRY_cont) _))
    (fj_scale_cont (fj_mul_cont (fj_mul_cont (fj_mul_cont (fj_const_cont _ angRight_cont) jRho_cont) jRX_cont) jRY_cont) _)
lemma jKPlus_cont:JointContinuous jKPlus:=by
  have U:=uPoint_cont.comp (continuous_snd:Continuous (Prod.snd:ℝ×Point→Point))
  have C:=uC_cont.comp (continuous_snd:Continuous (Prod.snd:ℝ×Point→Point))
  exact ⟨regularK_cont.comp (continuous_fst.mul U),C.const_mul _,(C.pow 2).const_mul _⟩
lemma jKMinus_cont:JointContinuous jKMinus:=by
  have U:=uPoint_cont.comp (continuous_snd:Continuous (Prod.snd:ℝ×Point→Point))
  have C:=uC_cont.comp (continuous_snd:Continuous (Prod.snd:ℝ×Point→Point))
  exact ⟨regularK_cont.comp (continuous_fst.mul U.neg),C.neg.const_mul _,(C.neg.pow 2).const_mul _⟩
lemma jKZero_cont:JointContinuous jKZero:=⟨jKPlus_cont.a,continuous_const,continuous_const⟩
lemma angularJet_cont:JointContinuous angularJet:=
  fj_add_cont (fj_add_cont (fj_mul_cont jPlus_cont jKPlus_cont) (fj_mul_cont jMinus_cont jKMinus_cont))
    (fj_mul_cont jZero_cont jKZero_cont)

lemma angleBoth_half(p:Point):angBoth (halfShift p)=angBoth p:=by
  unfold halfShift angBoth angU angV angJx angJy
  dsimp only
  rw [w_half,w_half,jac_half,jac_half]
  ring
lemma angleLeft_half(p:Point):angLeft (halfShift p)= -angLeft p:=by
  unfold halfShift angLeft angU angV angJx
  dsimp only
  rw [w_half,w_half,jac_half];ring
lemma angleRight_half(p:Point):angRight (halfShift p)= -angRight p:=by
  unfold halfShift angRight angU angV angJy
  dsimp only
  rw [w_half,w_half,jac_half];ring
lemma angleXRight_half(p:Point):angXRight (halfShift p)= -angXRight p:=by
  unfold halfShift angXRight angX angV angJy
  dsimp only
  rw [z_half,w_half,jac_half];ring
lemma angleL1_half(p:Point):angL1 (halfShift p)= -angL1 p:=by
  unfold halfShift angL1 angJx angJy;dsimp only;rw [jac_half,jac_half];ring
lemma angleL2_half(p:Point):angL2 (halfShift p)= -angL2 p:=by
  unfold halfShift angL2 angJx angJy;dsimp only;rw [jac_half,jac_half];ring
lemma angleLm_half(p:Point):angLm (halfShift p)= -angLm p:=by
  unfold halfShift angLm angJx angJy;dsimp only;rw [jac_half,jac_half];ring
lemma angleD_half(p:Point):uPoint (halfShift p)= -uPoint p:=by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg]
  change uC (halfShift p)= -uC p
  rw [uC_actual,uC_actual]
  unfold halfShift;dsimp only;rw [w_half,w_half];ring
lemma angleDC_half(p:Point):uC (halfShift p)= -uC p:=by unfold uC;rw [angleD_half,Complex.ofReal_neg]

lemma jRX_par(g:ℝ):JetParity (jRX g) (-1):=nq_parity g qS qS_shift qS_per
lemma jRY_par(g:ℝ):JetParity (jRY g) (-1):=by
  have H:=jRX_par g
  constructor <;> intro p
  · exact H.a (swapped p)
  · exact H.b (swapped p)
  · exact H.c (swapped p)
lemma jRho_par(g:ℝ):JetParity (jRho g) (-1):=nq_parity g qB qB_shift qB_per
lemma jBoth_par:JetParity jBoth 1:=fj_const_parity _ _ (by intro p;rw [one_mul,angleBoth_half])
lemma jLeft_par:JetParity jLeft (-1):=fj_const_parity _ _ (by intro p;rw [neg_one_mul,angleLeft_half])
lemma jRight_par:JetParity jRight (-1):=fj_const_parity _ _ (by intro p;rw [neg_one_mul,angleRight_half])
lemma jXRight_par:JetParity jXRight (-1):=fj_const_parity _ _ (by intro p;rw [neg_one_mul,angleXRight_half])
lemma jE1_par:JetParity jE1 1:=expFJ_parity _ angleL1_half
lemma jE2_par:JetParity jE2 1:=expFJ_parity _ angleL2_half
lemma jEm_par:JetParity jEm 1:=expFJ_parity _ angleLm_half

lemma even_mul_even{J K:FuncJet}(A:JetParity J 1)(B:JetParity K 1):JetParity (J*K) 1:=by simpa using fj_mul_parity A B
lemma even_mul_odd{J K:FuncJet}(A:JetParity J 1)(B:JetParity K (-1)):JetParity (J*K) (-1):=by simpa using fj_mul_parity A B
lemma odd_mul_even{J K:FuncJet}(A:JetParity J (-1))(B:JetParity K 1):JetParity (J*K) (-1):=by simpa using fj_mul_parity A B
lemma odd_mul_odd{J K:FuncJet}(A:JetParity J (-1))(B:JetParity K (-1)):JetParity (J*K) 1:=by simpa using fj_mul_parity A B

lemma jPlus_par(g:ℝ):JetParity (jPlus g) 1:=
  fj_add_parity (fj_add_parity (fj_add_parity (fj_add_parity
    (fj_scale_parity (even_mul_even (odd_mul_odd (even_mul_odd jBoth_par (jRY_par g)) (jRY_par g)) jE1_par) _)
    (fj_scale_parity (even_mul_even (odd_mul_odd (even_mul_odd jBoth_par (jRX_par g)) (jRY_par g)) jE2_par) _))
    (fj_scale_parity (even_mul_even (odd_mul_odd jLeft_par (jRY_par g)) jE1_par) _))
    (fj_scale_parity (even_mul_even (odd_mul_odd jRight_par (jRY_par g)) jE1_par) _))
    (even_mul_even (odd_mul_odd (even_mul_odd (odd_mul_odd jRight_par (jRho_par g)) (jRY_par g)) (jRY_par g)) jE1_par)
lemma jMinus_par(g:ℝ):JetParity (jMinus g) 1:=
  even_mul_even (odd_mul_odd (even_mul_odd (odd_mul_odd jRight_par (jRho_par g)) (jRX_par g)) (jRX_par g)) jEm_par
lemma jZero_par(g:ℝ):JetParity (jZero g) 1:=
  fj_add_parity (fj_add_parity
    (fj_scale_parity (odd_mul_odd (even_mul_odd jBoth_par (jRX_par g)) (jRY_par g)) _)
    (fj_scale_parity (odd_mul_odd jXRight_par (jRY_par g)) _))
    (fj_scale_parity (odd_mul_odd (even_mul_odd (odd_mul_odd jRight_par (jRho_par g)) (jRX_par g)) (jRY_par g)) _)
lemma jKPlus_par(g:ℝ):JetParity (jKPlus g) 1:=by
  constructor <;>intro p <;>unfold jKPlus <;> dsimp only
  · rw [angleD_half,show g*(-uPoint p)= -(g*uPoint p) by ring,regularK_even,one_mul]
  · rw [angleDC_half];ring
  · rw [angleDC_half,neg_sq];ring
lemma jKMinus_par(g:ℝ):JetParity (jKMinus g) 1:=by
  constructor <;>intro p <;>unfold jKMinus <;> dsimp only
  · rw [angleD_half,neg_neg,show g*(-uPoint p)= -(g*uPoint p) by ring,regularK_even,one_mul]
  · rw [angleDC_half,neg_neg];ring
  · rw [angleDC_half,neg_neg,neg_sq];ring
lemma jKZero_par(g:ℝ):JetParity (jKZero g) 1:=fj_const_parity _ _ (jKPlus_par g).a
lemma angularJet_par(g:ℝ):JetParity (angularJet g) 1:=
  fj_add_parity (fj_add_parity (even_mul_even (jPlus_par g) (jKPlus_par g))
    (even_mul_even (jMinus_par g) (jKMinus_par g))) (even_mul_even (jZero_par g) (jKZero_par g))

#print axioms angularJet_par
#print axioms angularJet_cont
end AdS5CFT4.Localization.CurvatureNotebookBessel
