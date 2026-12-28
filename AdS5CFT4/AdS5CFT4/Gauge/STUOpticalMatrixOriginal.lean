import AdS5CFT4.Gauge.STUOpticalMatrixScreened
/-! Recover the literal original three Maxwell momentum rows of
the charged STU plasma, not merely a transformed Banach system.
Use the true differentiable static frame and its inverse.
No assumption of differentiability of the Volterra slope itself. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Complex Matrix Set
open scoped Topology
def cs(P:Params)(u:ℝ):CMat:=cmat (S P u)
def cd(P:Params)(u:ℝ):CMat:=cmat (SD P u)
def ci(P:Params)(u:ℝ):CMat:=cmat (Sinv P u)
def cid(P:Params)(u:ℝ):CMat:=cmat (SinvD P u)
theorem trans_inverse(P:Params){u:ℝ}(hu:u∈Set.Icc 0 1):
    (cs P u)ᵀ*(ci P u)ᵀ=1∧(ci P u)ᵀ*(cs P u)ᵀ=1:=by
  unfold cs ci
  constructor
  · rw [←Matrix.transpose_mul,(cmat_inv P hu).2,Matrix.transpose_one]
  · rw [←Matrix.transpose_mul,(cmat_inv P hu).1,Matrix.transpose_one]
theorem trans_injective(P:Params){u:ℝ}(hu:u∈Set.Icc 0 1){x y:CVector}
    (E:(cs P u)ᵀ*ᵥx=(cs P u)ᵀ*ᵥy):x=y:=by
  have F:=congrArg (fun z=>(ci P u)ᵀ*ᵥz) E
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(trans_inverse P hu).2,
    Matrix.one_mulVec,Matrix.one_mulVec] at F
  exact F
def rawA(P:Params)(s:ℂ)(a:CV)(u:ℝ):CVector:=cs P u*ᵥWv P s a u
def rawD(P:Params)(s:ℂ)(a:CV)(u:ℝ):CVector:=
  cd P u*ᵥWv P s a u+cs P u*ᵥWd P s a u
def aux(P:Params)(s:ℂ)(a:CV)(u:ℝ):CVector:=(ci P u)ᵀ*ᵥJv P s a u
def auxD(P:Params)(s:ℂ)(a:CV)(u:ℝ):CVector:=
  (cid P u)ᵀ*ᵥJv P s a u+(ci P u)ᵀ*ᵥ(s•(alphaEff P u*ᵥWd P s a u))
def rawJ(P:Params)(s:ℂ)(a:CV)(u:ℝ):CVector:=
  Sflux P u*ᵥWv P s a u+aux P s a u
theorem rawAjet(P:Params)(s:ℂ)(a:CV)(u:ℝ)(i:I):
    HasDerivAt (fun t=>rawA P s a t i) (rawD P s a u i) u:=
  matVec_jet (fun l j=>(S_jet P u l j).ofReal_comp) (Wvjet P s a u) i
theorem auxjet(P:Params)(s:ℂ)(a:CV){u:ℝ}(hu:u∈Set.Ioo 0 1)(i:I):
    HasDerivAt (fun t=>aux P s a t i) (auxD P s a u i) u:=
  matVec_jet (fun l j=>(Sinv_jet P ⟨hu.1.le,hu.2.le⟩ j l).ofReal_comp) (Jvjet P s a hu) i
theorem aux_eq(P:Params){s:ℂ}(hs:Volterra.good (input P) s)(a:CV){u:ℝ}(hu:u∈Set.Ioo 0 1):
    aux P s a u=Kmat P u*ᵥ(cs P u*ᵥWd P s a u)-s•(alphamat P u*ᵥrawA P s a u):=by
  apply trans_injective P ⟨hu.1.le,hu.2.le⟩
  unfold aux rawA
  rw [Matrix.mulVec_mulVec,(trans_inverse P ⟨hu.1.le,hu.2.le⟩).1,Matrix.one_mulVec,
    Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  unfold cs
  rw [transformed_K P hu.1,transformed_alpha P hu.1]
  exact (actual_Jv P hs a hu).symm
theorem auxD_identity(P:Params)(s:ℂ)(a:CV){u:ℝ}(hu:u∈Set.Ioo 0 1):
    (cd P u)ᵀ*ᵥaux P s a u+(cs P u)ᵀ*ᵥauxD P s a u=
      s•(alphaEff P u*ᵥWd P s a u):=by
  ext i
  have E:=matVec_jet (fun l j=>(S_jet P u j l).ofReal_comp) (auxjet P s a hu) i
  have F:(fun t=>((cs P t)ᵀ*ᵥaux P s a t) i)=ᶠ[𝓝 u](fun t=>Jv P s a t i):=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    unfold aux
    rw [Matrix.mulVec_mulVec,(trans_inverse P ⟨ht.1.le,ht.2.le⟩).1,Matrix.one_mulVec]
  exact E.unique ((Jvjet P s a hu i).congr_of_eventuallyEq F)
theorem rawJ_identity(P:Params){s:ℂ}(hs:Volterra.good (input P) s)(a:CV){u:ℝ}(hu:u∈Set.Ioo 0 1):
    rawJ P s a u=Kmat P u*ᵥrawD P s a u-s•(alphamat P u*ᵥrawA P s a u):=by
  unfold rawJ rawD
  rw [aux_eq P hs a hu,Matrix.mulVec_add]
  unfold Sflux cd
  rw [←Matrix.mulVec_mulVec]
  abel
set_option maxHeartbeats 500000 in
theorem rawJ_derivative(P:Params){s:ℂ}(hs:Volterra.good (input P) s)(a:CV){u:ℝ}(hu:u∈Set.Ioo 0 1):
    (massmat P u*cmat (S P u))*ᵥWv P s a u+Sflux P u*ᵥWd P s a u+auxD P s a u=
      massmat P u*ᵥrawA P s a u+s•(alphamat P u*ᵥrawD P s a u):=by
  have E:=auxD_identity P s a hu
  have X:(cs P u)ᵀ*ᵥauxD P s a u=s•(alphaEff P u*ᵥWd P s a u)-(cd P u)ᵀ*ᵥaux P s a u:=by
    rw [←E];abel
  have K:(cs P u)ᵀ*ᵥ(Sflux P u*ᵥWd P s a u)=
      (cd P u)ᵀ*ᵥ(Kmat P u*ᵥ(cs P u*ᵥWd P s a u)):=by
    unfold Sflux cs cd
    simp only [Matrix.mulVec_mulVec]
    rw [←Matrix.mul_assoc,K_symm P hu.1,Matrix.mul_assoc]
  have A:(cd P u)ᵀ*ᵥ(alphamat P u*ᵥrawA P s a u)=
      (cs P u)ᵀ*ᵥ(alphamat P u*ᵥ(cd P u*ᵥWv P s a u)):=by
    unfold rawA cs cd
    simp only [Matrix.mulVec_mulVec]
    rw [←Matrix.mul_assoc,←alpha_symm P hu.1,Matrix.mul_assoc]
  have B:alphaEff P u*ᵥWd P s a u=
      (cs P u)ᵀ*ᵥ(alphamat P u*ᵥ(cs P u*ᵥWd P s a u)):=by
    unfold cs alphaEff
    rw [←transformed_alpha P hu.1]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  apply trans_injective P ⟨hu.1.le,hu.2.le⟩
  rw [←Matrix.mulVec_mulVec]
  change (cs P u)ᵀ*ᵥ(massmat P u*ᵥrawA P s a u+Sflux P u*ᵥWd P s a u+auxD P s a u)=_
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul]
  rw [K,X,aux_eq P hs a hu,Matrix.mulVec_sub,Matrix.mulVec_smul,A,B]
  unfold rawD
  simp only [Matrix.mulVec_add,smul_add]
  set X0:=(cs P u)ᵀ*ᵥ(massmat P u*ᵥrawA P s a u)
  set X1:=(cd P u)ᵀ*ᵥ(Kmat P u*ᵥ(cs P u*ᵥWd P s a u))
  set X2:=s•((cs P u)ᵀ*ᵥ(alphamat P u*ᵥ(cs P u*ᵥWd P s a u)))
  set X3:=s•((cs P u)ᵀ*ᵥ(alphamat P u*ᵥ(cd P u*ᵥWv P s a u)))
  abel
theorem rawJjet(P:Params){s:ℂ}(hs:Volterra.good (input P) s)(a:CV){u:ℝ}(hu:u∈Set.Ioo 0 1)(i:I):
    HasDerivAt (fun t=>rawJ P s a t i)
      ((massmat P u*ᵥrawA P s a u+s•(alphamat P u*ᵥrawD P s a u)) i) u:=by
  have E:=matVec_jet (fun l j=>Sflux_jet P hu.1 l j) (Wvjet P s a u) i
  apply (E.add (auxjet P s a hu i)).congr_deriv
  rw [←rawJ_derivative P hs a hu]
  rfl
#print axioms rawJ_identity
#print axioms rawJjet
end AdS5CFT4.Gauge.STUOptical
