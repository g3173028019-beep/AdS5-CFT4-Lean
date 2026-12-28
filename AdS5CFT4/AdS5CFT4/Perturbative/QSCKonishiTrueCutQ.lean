import AdS5CFT4.Perturbative.QSCKonishiCutRootContinuous

/-! Actual Q_i and continued Q_i obtained from the same
constructed mixed Q(u+i/2) and the literal two P banks,
as in the original QSC Eqs.(9)-(10). This supplies a
genuine continuous cut observable for nonlinear gluing,
not a free sampled boundary vector. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter BigOperators
open AdS5CFT4.Perturbative.QSC.ShortCut (upperRoot upperRoot_map upperSide lowerSide)
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def trialQRaw(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)(u:ℂ):Vec4:=
  downQ (chiAction (laurentP g (trialLaurent g d c) u)) (q (u+I/2))

def cutQRaw(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)(b:Bool)(t:ℝ):Vec4:=
  downQ (chiAction (trialBankP g d c b t)) (q ((t:ℂ)+I/2))

def rootQRaw(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)(x:ℂ):Vec4:=
  downQ (chiAction (laurentAtRoot (trialLaurent g d c) x)) (q (rapidity g x+I/2))

def physicalTrialQ {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c):ℂ→Vec4:=
  trialQRaw g d c T.mixed.Q

def trialCutQ {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c):Bool→ℝ→Vec4:=
  cutQRaw g d c T.mixed.Q

def trialRootQ {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c):ℂ→Vec4:=
  rootQRaw g d c T.mixed.Q

theorem chiAction_continuous:Continuous chiAction:=by
  apply continuous_pi
  intro a
  fin_cases a
  · exact (continuous_apply 3).neg
  · exact continuous_apply 2
  · exact (continuous_apply 1).neg
  · exact continuous_apply 0

theorem actual_downQ_continuous:Continuous (fun X:Vec4×Mat4=>downQ X.1 X.2):=by
  apply continuous_pi
  intro i
  unfold downQ
  simp only [Pi.neg_apply,vecMul,dotProduct,Fin.sum_univ_four]
  fun_prop

theorem downQ_continuousAt {X:Type*}[TopologicalSpace X](r:X→Vec4)(q:X→Mat4)(x:X)
    (A:ContinuousAt r x)(B:ContinuousAt q x):ContinuousAt (fun t=>downQ (r t) (q t)) x:=by
  exact ContinuousAt.comp (f:=fun t:X=>(r t,q t)) (g:=fun Y:Vec4×Mat4=>downQ Y.1 Y.2)
    actual_downQ_continuous.continuousAt (A.prodMk B)

theorem downQ_tendsto {X:Type*}(l:Filter X)(r:X→Vec4)(q:X→Mat4)(v:Vec4)(M:Mat4)
    (A:Tendsto r l (𝓝 v))(B:Tendsto q l (𝓝 M)):
    Tendsto (fun t=>downQ (r t) (q t)) l (𝓝 (downQ v M)):=by
  apply tendsto_pi_nhds.mpr
  intro i
  have R(a:Fin 4):Tendsto (fun t=>r t a) l (𝓝 (v a)):=(tendsto_pi_nhds.mp A) a
  have Q(a:Fin 4):Tendsto (fun t=>q t a i) l (𝓝 (M a i)):=tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp B) a) i
  have J(a:Fin 4):Tendsto (fun t=>r t a*q t a i) l (𝓝 (v a*M a i)):=(R a).mul (Q a)
  unfold downQ
  simp only [Pi.neg_apply,vecMul,dotProduct,Fin.sum_univ_four]
  exact ((((J 0).add (J 1)).add (J 2)).add (J 3)).neg

theorem mixed_half_continuousAt(q:ℂ→Mat4)(D:∀z,0<z.im→MatrixDiffAt q z)(t:ℝ):
    ContinuousAt (fun u:ℂ=>q (u+I/2)) (t:ℂ):=by
  have H:0<((t:ℂ)+I/2).im:=by norm_num [Complex.add_im]
  have A:ContinuousAt q ((t:ℂ)+I/2):=by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro i
    exact (D _ H a i).continuousAt
  have C:ContinuousAt (fun u:ℂ=>u+I/2) (t:ℂ):=by fun_prop
  exact ContinuousAt.comp (f:=fun u:ℂ=>u+I/2) (g:=q) A C

theorem raw_cutQ_continuous(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)(D:∀z,0<z.im→MatrixDiffAt q z)
    (G:0<g)(b:Bool):Continuous (cutQRaw g d c q b):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  have A:ContinuousAt (fun t=>chiAction (trialBankP g d c b t)) t:=
    (chiAction_continuous.comp (trialBankP_continuous g d G c b)).continuousAt
  have B:ContinuousAt (fun t:ℝ=>q ((t:ℂ)+I/2)) t:=
    ContinuousAt.comp (f:=fun t:ℝ=>(t:ℂ)) (g:=fun u:ℂ=>q (u+I/2)) (mixed_half_continuousAt q D t) Complex.continuous_ofReal.continuousAt
  change ContinuousAt (fun t=>downQ (chiAction (trialBankP g d c b t)) (q ((t:ℂ)+I/2))) t
  exact downQ_continuousAt (fun t=>chiAction (trialBankP g d c b t)) (fun t:ℝ=>q ((t:ℂ)+I/2)) t A B

theorem raw_trialQ_bank(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)
    (D:∀z,0<z.im→MatrixDiffAt q z)(G:0<g)(t:ℝ)(H:|t|<2*g)(b:Bool):
    Tendsto (trialQRaw g d c q) (𝓝[if b then lowerSide else upperSide] (t:ℂ)) (𝓝 (cutQRaw g d c q b t)):=by
  have J:Tendsto (laurentP g (trialLaurent g d c))
      (𝓝[if b then lowerSide else upperSide] (t:ℂ)) (𝓝 (trialBankP g d c b t)):=by
    cases b
    · exact actual_trialP_upper_bank g d G c t H
    · exact actual_trialP_lower_bank g d G c t H
  have A:Tendsto (fun u=>chiAction (laurentP g (trialLaurent g d c) u))
      (𝓝[if b then lowerSide else upperSide] (t:ℂ)) (𝓝 (chiAction (trialBankP g d c b t))):=
    chiAction_continuous.continuousAt.tendsto.comp J
  have B: Tendsto (fun u:ℂ=>q (u+I/2)) (𝓝[if b then lowerSide else upperSide] (t:ℂ)) (𝓝 (q ((t:ℂ)+I/2))):=
    (mixed_half_continuousAt q D t).tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun u=>downQ (chiAction (laurentP g (trialLaurent g d c) u)) (q (u+I/2)))
     _ (𝓝 (downQ (chiAction (trialBankP g d c b t)) (q ((t:ℂ)+I/2))))
  exact downQ_tendsto _ (fun u=>chiAction (laurentP g (trialLaurent g d c) u)) (fun u=>q (u+I/2)) _ _ A B

theorem raw_rootQ_upperBank(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)(G:0<g)
    (t:ℝ)(H:|t|<2*g):rootQRaw g d c q (upperRoot g t)=cutQRaw g d c q false t:=by
  unfold rootQRaw cutQRaw trialBankP
  rw [upperRoot_map g t G H]
  rfl

theorem raw_rootQ_exterior(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)(G:0<g)
    (u:ℂ)(U:0<u.im):rootQRaw g d c q (AdS5CFT4.Perturbative.QSC.ShortCut.exterior g u)=trialQRaw g d c q u:=by
  unfold rootQRaw trialQRaw
  rw [(AdS5CFT4.Perturbative.QSC.ShortCut.exterior_spec g u G (upper_slit g u U)).2]
  rfl

theorem trialCutQ_continuous {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)(G:0<g)(b:Bool):
    Continuous (trialCutQ T b):=raw_cutQ_continuous g d c T.mixed.Q T.mixed.upperHolomorphic G b

theorem actual_trialQ_upper_bank {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)(G:0<g)
    (t:ℝ)(H:|t|<2*g):
    Tendsto (physicalTrialQ T) (𝓝[upperSide] (t:ℂ)) (𝓝 (trialCutQ T false t)):=
  raw_trialQ_bank g d c T.mixed.Q T.mixed.upperHolomorphic G t H false

theorem actual_trialQ_continued_bank {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)(G:0<g)
    (t:ℝ)(H:|t|<2*g):
    Tendsto (physicalTrialQ T) (𝓝[lowerSide] (t:ℂ)) (𝓝 (trialCutQ T true t)):=
  raw_trialQ_bank g d c T.mixed.Q T.mixed.upperHolomorphic G t H true

theorem trialRootQ_upperBank {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)(G:0<g)
    (t:ℝ)(H:|t|<2*g):trialRootQ T (upperRoot g t)=trialCutQ T false t:=
  raw_rootQ_upperBank g d c T.mixed.Q G t H

theorem trialRootQ_exterior {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)(G:0<g)
    (u:ℂ)(U:0<u.im):trialRootQ T (AdS5CFT4.Perturbative.QSC.ShortCut.exterior g u)=physicalTrialQ T u:=
  raw_rootQ_exterior g d c T.mixed.Q G u U

#print axioms trialCutQ_continuous
#print axioms actual_trialQ_upper_bank
#print axioms actual_trialQ_continued_bank
end AdS5CFT4.Perturbative.QSC.MixedQ
