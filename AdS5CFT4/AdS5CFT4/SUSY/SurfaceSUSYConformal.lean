import AdS5CFT4.SUSY.SurfaceSUSYClifford
import AdS5CFT4.SUSY.SurfaceSUSYJets
/-! Both actual Poincare and superconformal local gaugino
variations for a nonzero Gukov–Witten residue. Derive the shared
four-gamma projector on each actual Weyl seed, including the
essential conformal −2Φ_iΓ_i term. This is on the punctured
Cartan background, where commutators and F are zero. No claim
about products of defect delta distributions or a quantum
definition of the defect. -/
noncomputable section
open Matrix BigOperators Real Complex
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

lemma U_H:U*gwH=X*Y*V:=by
 unfold gwH
 calc
  _=(U*X)*Y*U*V:=by noncomm_ring
  _= -X*(U*Y)*U*V:=by rw [sg_anti 2 0 (by decide)];noncomm_ring
  _=X*Y*(U*U)*V:=by rw [sg_anti 2 1 (by decide)];noncomm_ring
  _=_:=by rw [sg_sq 2 (by decide),mul_one]
lemma V_H:V*gwH= -(X*Y*U):=by
 unfold gwH
 calc
  _=(V*X)*Y*U*V:=by noncomm_ring
  _= -X*(V*Y)*U*V:=by rw [sg_anti 3 0 (by decide)];noncomm_ring
  _=X*Y*(V*U)*V:=by rw [sg_anti 3 1 (by decide)];noncomm_ring
  _= -(X*Y*U)*(V*V):=by rw [sg_anti 3 2 (by decide)];noncomm_ring
  _=_:=by rw [sg_sq 3 (by decide),mul_one]
lemma XYU_on_minus(v:V32)(h:gwH *ᵥ v= -v):
 (X*Y*U) *ᵥ v=V *ᵥ v:=by
 have E:=congrArg (fun w:V32=>V *ᵥ w) h
 rw [Matrix.mulVec_mulVec,V_H,Matrix.neg_mulVec,Matrix.mulVec_neg,neg_inj] at E
 exact E
lemma XYV_on_minus(v:V32)(h:gwH *ᵥ v= -v):
 (X*Y*V) *ᵥ v= -(U *ᵥ v):=by
 have E:=congrArg (fun w:V32=>U *ᵥ w) h
 rwa [Matrix.mulVec_mulVec,U_H,Matrix.mulVec_neg] at E
lemma HX_anti:gwH*X= -(X*gwH):=by
 unfold gwH
 calc
  _=X*Y*U*(V*X):=by noncomm_ring
  _= -(X*Y*(U*X)*V):=by rw [sg_anti 3 0 (by decide)];noncomm_ring
  _=X*(Y*X)*U*V:=by rw [sg_anti 2 0 (by decide)];noncomm_ring
  _=_:=by rw [sg_anti 1 0 (by decide)];noncomm_ring
lemma HY_anti:gwH*Y= -(Y*gwH):=by
 unfold gwH
 calc
  _=X*Y*U*(V*Y):=by noncomm_ring
  _= -(X*Y*(U*Y)*V):=by rw [sg_anti 3 1 (by decide)];noncomm_ring
  _=(X*Y)*Y*U*V:=by rw [sg_anti 2 1 (by decide)];noncomm_ring
  _=_:=by rw [show Y*(X*Y*U*V)=(Y*X)*Y*U*V by noncomm_ring,sg_anti 1 0 (by decide)];noncomm_ring
lemma sg_pair_comm(i j k:Fin 6)(h:i≠j)(h':i≠k):
 sg i*(sg j*sg k)=(sg j*sg k)*sg i:=by
 rw [←mul_assoc,sg_anti i j h,neg_mul,mul_assoc,sg_anti i k h',mul_neg,neg_neg,←mul_assoc]
lemma sgH_comm(i:Fin 6)(h0:i≠0)(h1:i≠1)(h2:i≠2)(h3:i≠3):
 gwH*sg i=sg i*gwH:=by
 unfold gwH
 calc
  _=(X*Y)*((U*V)*sg i):=by noncomm_ring
  _=(X*Y)*(sg i*(U*V)):=by rw [sg_pair_comm i 2 3 h2 h3]
  _=((X*Y)*sg i)*(U*V):=by noncomm_ring
  _=(sg i*(X*Y))*(U*V):=by rw [sg_pair_comm i 0 1 h0 h1]
  _=_:=by noncomm_ring
lemma HD_comm:gwH*D=D*gwH:=sgH_comm 4 (by decide) (by decide) (by decide) (by decide)
lemma HT_comm:gwH*T=T*gwH:=sgH_comm 5 (by decide) (by decide) (by decide) (by decide)
def xSlash(t l x y:ℝ):M32:=(t:ℂ) • T+(l:ℂ) • D+(x:ℂ) • X+(y:ℂ) • Y
def transSlash(x y:ℝ):M32:=(x:ℂ) • X+(y:ℂ) • Y
def scalarSlash(w:ℂ):M32:=(w.re:ℂ) • U+(w.im:ℂ) • V
lemma proj_xSlash(t l x y:ℝ)(v:V32)(h:gwH *ᵥ v= -v):
 (1+gwH) *ᵥ (xSlash t l x y *ᵥ v)=(2:ℂ) • (transSlash x y *ᵥ v):=by
 have ET:gwH *ᵥ (T *ᵥ v)= -(T *ᵥ v):=by
  rw [Matrix.mulVec_mulVec,HT_comm,←Matrix.mulVec_mulVec,h,Matrix.mulVec_neg]
 have ED:gwH *ᵥ (D *ᵥ v)= -(D *ᵥ v):=by
  rw [Matrix.mulVec_mulVec,HD_comm,←Matrix.mulVec_mulVec,h,Matrix.mulVec_neg]
 have EX:gwH *ᵥ (X *ᵥ v)=X *ᵥ v:=by
  rw [Matrix.mulVec_mulVec,HX_anti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,h,Matrix.mulVec_neg,neg_neg]
 have EY:gwH *ᵥ (Y *ᵥ v)=Y *ᵥ v:=by
  rw [Matrix.mulVec_mulVec,HY_anti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,h,Matrix.mulVec_neg,neg_neg]
 rw [Matrix.add_mulVec,Matrix.one_mulVec,xSlash,transSlash]
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,ET,ED,EX,EY]
 module
lemma pref_X(a b:ℝ):gradPref a b*X= -((a:ℂ) • U+(b:ℂ) • V):=by
 rw [gradPref,add_mul,smul_mul_assoc,smul_mul_assoc,
  show X*U*X= -U by rw [mul_assoc,sg_anti 2 0 (by decide),mul_neg,←mul_assoc,sg_sq 0 (by decide),one_mul],
  show X*V*X= -V by rw [mul_assoc,sg_anti 3 0 (by decide),mul_neg,←mul_assoc,sg_sq 0 (by decide),one_mul],
  smul_neg,smul_neg,←neg_add]
lemma pref_Y(a b:ℝ):gradPref a b*Y= -((a:ℂ) • (X*Y*U)+(b:ℂ) • (X*Y*V)):=by
 rw [gradPref,add_mul,smul_mul_assoc,smul_mul_assoc,
  show X*U*Y= -(X*Y*U) by rw [mul_assoc,sg_anti 2 1 (by decide),mul_neg,←mul_assoc],
  show X*V*Y= -(X*Y*V) by rw [mul_assoc,sg_anti 3 1 (by decide),mul_neg,←mul_assoc],
  smul_neg,smul_neg,←neg_add]
theorem pref_trans(a b x y:ℝ)(v:V32)(h:gwH *ᵥ v= -v):
 gradPref a b *ᵥ (transSlash x y *ᵥ v)=
 scalarSlash (- (zcoord x y * ((a:ℂ)+Complex.I*(b:ℂ)))) *ᵥ v:=by
 rw [Matrix.mulVec_mulVec,transSlash,mul_add,mul_smul_comm,mul_smul_comm,pref_X,pref_Y]
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.neg_mulVec,XYU_on_minus v h,XYV_on_minus v h]
 unfold scalarSlash zcoord
 simp only [Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
   Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Matrix.add_mulVec,Matrix.smul_mulVec]
 push_cast
 module

def pVariation(b:ℂ)(x y:ℝ)(u:V32):V32:=
 let g:=grad b (zcoord x y)
 gradMatrix g.re g.im *ᵥ u
def sVariation(b:ℂ)(t l x y:ℝ)(v:V32):V32:=
 let g:=grad b (zcoord x y)
 gradMatrix g.re g.im *ᵥ (xSlash t l x y *ᵥ v)-
 (2:ℂ) • (scalarSlash (phi b (zcoord x y)) *ᵥ v)
theorem p_iff(b:ℂ)(x y:ℝ)(hb:b≠0)(hz:zcoord x y≠0)(u:V32):
 pVariation b x y u=0↔gwH *ᵥ u= -u:=by
 unfold pVariation
 apply poincare_gradient_iff
 have E:0<Complex.normSq (grad b (zcoord x y)):=Complex.normSq_pos.mpr (grad_nonzero hb hz)
 simpa [Complex.normSq_apply,pow_two] using E
theorem s_suffices(b:ℂ)(t l x y:ℝ)(hz:zcoord x y≠0)(v:V32)(h:gwH *ᵥ v= -v):
 sVariation b t l x y v=0:=by
 dsimp only [sVariation]
 rw [grad_factor,←Matrix.mulVec_mulVec,proj_xSlash t l x y v h,Matrix.mulVec_smul,pref_trans _ _ x y v h]
 have E:((grad b (zcoord x y)).re:ℂ)+Complex.I*((grad b (zcoord x y)).im:ℂ)=grad b (zcoord x y):=by
  apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im]
 rw [E,phi_grad_relation b _ hz,sub_self]
lemma s_l_increment(b:ℂ)(x y:ℝ)(v:V32):
 sVariation b 0 1 x y v=sVariation b 0 0 x y v+pVariation b x y (D *ᵥ v):=by
 unfold sVariation pVariation xSlash
 simp only [Complex.ofReal_zero,zero_smul,Complex.ofReal_one,one_smul,zero_add,Matrix.add_mulVec,Matrix.mulVec_add]
 abel
lemma D_inj:Function.Injective (fun v:V32=>D *ᵥ v):=by
 intro u v h
 have E:=congrArg (fun w:V32=>D *ᵥ w) h
 rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,sg_sq 4 (by decide),Matrix.one_mulVec,Matrix.one_mulVec] at E
/-- The combined variation for all parallel defect positions,
with each fixed nonzero transverse point, determines both
independent Poincare and conformal projector conditions. -/
theorem all_variations_iff(b:ℂ)(x y:ℝ)(hb:b≠0)(hz:zcoord x y≠0)(u v:V32):
 (∀t l:ℝ,pVariation b x y u+sVariation b t l x y v=0)
 ↔gwH *ᵥ u= -u ∧ gwH *ᵥ v= -v:=by
 constructor
 · intro H
   have E:=H 0 1
   have F:=H 0 0
   rw [s_l_increment,←add_assoc,F,zero_add] at E
   have J:gwH *ᵥ (D *ᵥ v)= -(D *ᵥ v):=(p_iff b x y hb hz _).mp E
   rw [Matrix.mulVec_mulVec,HD_comm,←Matrix.mulVec_mulVec,←Matrix.mulVec_neg] at J
   have Vh:=D_inj J
   rw [s_suffices b 0 0 x y hz v Vh,add_zero] at F
   exact ⟨(p_iff b x y hb hz u).mp F,Vh⟩
 · rintro ⟨U,V⟩ t l
   rw [(p_iff b x y hb hz u).mpr U,s_suffices b t l x y hz v V,add_zero]
#print axioms pref_trans
#print axioms s_suffices
#print axioms all_variations_iff
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
