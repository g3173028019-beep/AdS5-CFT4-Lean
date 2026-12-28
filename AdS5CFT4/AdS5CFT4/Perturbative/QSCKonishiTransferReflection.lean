import AdS5CFT4.Perturbative.QSCKonishiLaurentReality

/-! Genuine reflection covariance of every original
rank-one transfer matrix and the actual finite ordered
upper orbit product. Requires the physical source
reflection on the regular upper half-plane only. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped ComplexConjugate Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def UpperReflect(s:Vec4)(P:ℂ→Vec4):Prop:=
  ∀z,0<z.im→∀a,P (upperFlip z) a=rowFlip s a*conj (P z a)

theorem actual_laurent_upper_reflect(s:Vec4)(f:Fin 4→ℂ→ℂ)(R:LaurentReality s f)(S:PhysicalRealitySigns s)(g:ℝ)(G:0<g):
    UpperReflect s (laurentP g f) ∧ UpperReflect s (fun z=>chiAction (laurentP g f z)):=by
  have P:UpperReflect s (laurentP g f):=fun z Z a=>actual_P_flip s f S.1 R g G z Z a
  refine ⟨P,?_⟩
  intro z Z a
  have H:laurentP g f (upperFlip z)=fun b=>rowFlip s b*conj (laurentP g f z b):=funext (P z Z)
  change chiAction (laurentP g f (upperFlip z)) a=rowFlip s a*conj (chiAction (laurentP g f z) a)
  rw [H,chi_conj_reality s S]

theorem U_reflect(s:Vec4)(Sign:RowSigns s)(p r:Vec4):
    U (fun a=>rowFlip s a*conj (p a)) (fun a=>rowFlip s a*conj (r a))=
      diagonal (rowFlip s)*conjMat (U p r)*diagonal (rowFlip s):=by
  ext a b
  rw [mul_diagonal,diagonal_mul]
  unfold U conjMat
  simp only [Matrix.add_apply,vecMulVec_apply,map_add,map_mul]
  by_cases E:a=b
  · subst b
    simp only [Matrix.one_apply_eq,map_one]
    calc
      _=rowFlip s a*(1+conj (p a)*conj (r a))*rowFlip s a:=by
        rw [show rowFlip s a*(1+conj (p a)*conj (r a))*rowFlip s a=
          rowFlip s a*rowFlip s a+(rowFlip s a*conj (p a))*(rowFlip s a*conj (r a)) by ring,
          rowFlip_square s Sign]
      _= rowFlip s a*(1+conj (p a)*conj (r a))*rowFlip s a:=rfl
  · simp [Matrix.one_apply,E]
    ring

theorem zTransfer_reflect(s:Vec4)(Sign:RowSigns s)(P R:ℂ→Vec4)(PR:UpperReflect s P)(RR:UpperReflect s R)
    (z:ℂ)(Z:0<z.im):
    zTransfer P R (upperFlip z)=diagonal (rowFlip s)*conjMat (zTransfer P R z)*diagonal (rowFlip s):=by
  have H:0<(z+I/2).im:=by simp [Complex.add_im,Complex.div_im];linarith
  unfold zTransfer
  rw [←upperFlip_half]
  rw [show P (upperFlip (z+I/2))=(fun a=>rowFlip s a*conj (P (z+I/2) a)) from funext (PR _ H),
      show R (upperFlip (z+I/2))=(fun a=>rowFlip s a*conj (R (z+I/2) a)) from funext (RR _ H)]
  exact U_reflect s Sign _ _

theorem zChain_reflect(s:Vec4)(Sign:RowSigns s)(P R:ℂ→Vec4)(PR:UpperReflect s P)(RR:UpperReflect s R)
    (z:ℂ)(Z:0<z.im)(n:ℕ):
    zChain P R (upperFlip z) n=diagonal (rowFlip s)*conjMat (zChain P R z n)*diagonal (rowFlip s):=by
  let D:=diagonal (rowFlip s)
  have DD:D*D=1:=diag_rowFlip_square s Sign
  change zChain P R (upperFlip z) n=D*conjMat (zChain P R z n)*D
  induction n with
  | zero =>simp [zChain,conjMat_one,DD]
  | succ n ih =>
    have A:0<(rising z n).im:=by rw [rising_im];positivity
    rw [zChain,zChain,ih,←upperFlip_rising,zTransfer_reflect s Sign P R PR RR _ A,conjMat_mul]
    change D*conjMat (zChain P R z n)*D*(D*conjMat (zTransfer P R (rising z n))*D)=_
    calc
      _=D*conjMat (zChain P R z n)*(D*D)*conjMat (zTransfer P R (rising z n))*D:=by noncomm_ring
      _=_:=by rw [DD,mul_one];noncomm_ring

#print axioms actual_laurent_upper_reflect
#print axioms zChain_reflect
end AdS5CFT4.Perturbative.QSC.MixedQ
