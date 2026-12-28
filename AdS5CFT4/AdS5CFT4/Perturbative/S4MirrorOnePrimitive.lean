import AdS5CFT4.Perturbative.S4MirrorOnePartial
/-! # Direct real antiderivative of the Q=1 mirror kernel
Use elementary rational, arctan, and logarithmic primitives. Individual
odd Cauchy terms are not integrated separately on the whole line; the
paired logarithm is kept intact. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Real Filter MeasureTheory

def centralPrimitive(q:ℝ):ℝ:=104560/194481*arctan q+
  11195/18522*(q/(1+q^2))+40/147*(q/(1+q^2)^2)+32/63*(q/(1+q^2)^3)

theorem central_jet(q:ℝ):HasDerivAt centralPrimitive (centralTerm q) q:=by
  have H:1+q^2≠0:=by positivity
  have E:HasDerivAt (fun x:ℝ=>1+x^2) (2*q) q:=by
    convert (hasDerivAt_const q (1:ℝ)).add ((hasDerivAt_id q).pow 2) using 1
    · rfl
    · simp [id]
      <;>ring
  unfold centralPrimitive centralTerm
  have F:=((hasDerivAt_arctan q).const_mul (104560/194481)).add
    (((hasDerivAt_id q).div E H).const_mul (11195/18522))
  have G:= F.add (((hasDerivAt_id q).div (E.pow 2) (pow_ne_zero 2 H)).const_mul (40/147))
  have J:= G.add (((hasDerivAt_id q).div (E.pow 3) (pow_ne_zero 3 H)).const_mul (32/63))
  convert J using 1
  · rfl
  · simp only [id_eq,Pi.pow_apply]
    norm_num
    field_simp [H] <;>ring

def shiftC(a:ℝ):ℝ:=(coeffA (a^2)*(a^2+4)-coeffB (a^2))/(4*a*(a^2+4))
def shiftD(u:ℝ):ℝ:=(coeffA u*(u+4)+coeffB u)/(4*(u+4))
def pairPrimitive(a q:ℝ):ℝ:=
  shiftC a/2*(log ((q-a)^2+4)-log ((q+a)^2+4))+
  shiftD (a^2)/2*(arctan ((q-a)/2)+arctan ((q+a)/2))

theorem pair_rational {a:ℝ}(H:a≠0)(q:ℝ):
    shiftC a*((q-a)/((q-a)^2+4)-(q+a)/((q+a)^2+4))+
    shiftD (a^2)*(1/((q-a)^2+4)+1/((q+a)^2+4))=pairTerm (a^2) q:=by
  unfold shiftC shiftD pairTerm
  rw [pair_shift]
  have P:(q-a)^2+4≠0:=by positivity
  have M:(q+a)^2+4≠0:=by positivity
  have S:a^2+4≠0:=by positivity
  field_simp [P,M,S,H] <;>ring

set_option maxHeartbeats 800000 in
theorem pair_jet {a:ℝ}(H:a≠0)(q:ℝ):HasDerivAt (pairPrimitive a) (pairTerm (a^2) q) q:=by
  have X:HasDerivAt (fun x:ℝ=>x-a) 1 q:=by simpa using (hasDerivAt_id q).sub_const a
  have Y:HasDerivAt (fun x:ℝ=>x+a) 1 q:=by simpa using (hasDerivAt_id q).add_const a
  have P:(q-a)^2+4≠0:=by positivity
  have M:(q+a)^2+4≠0:=by positivity
  have U:HasDerivAt (fun x:ℝ=>log ((x-a)^2+4)) (((q-a)^2+4)⁻¹*(2*(q-a))) q:=by
    convert (hasDerivAt_log P).comp q ((X.pow 2).add_const 4) using 1
    · rfl
    · ring
  have V:HasDerivAt (fun x:ℝ=>log ((x+a)^2+4)) (((q+a)^2+4)⁻¹*(2*(q+a))) q:=by
    convert (hasDerivAt_log M).comp q ((Y.pow 2).add_const 4) using 1
    · rfl
    · ring
  have R:HasDerivAt (fun x:ℝ=>arctan ((x-a)/2)) (2/((q-a)^2+4)) q:=by
    convert (hasDerivAt_arctan ((q-a)/2)).comp q (X.div_const 2) using 1
    · rfl
    · field_simp [P,show 1+((q-a)/2)^2≠0 by positivity] <;>ring
  have S:HasDerivAt (fun x:ℝ=>arctan ((x+a)/2)) (2/((q+a)^2+4)) q:=by
    convert (hasDerivAt_arctan ((q+a)/2)).comp q (Y.div_const 2) using 1
    · rfl
    · field_simp [M,show 1+((q+a)/2)^2≠0 by positivity] <;>ring
  unfold pairPrimitive
  rw [←pair_rational H q]
  convert ((U.sub V).const_mul (shiftC a/2)).add ((R.add S).const_mul (shiftD (a^2)/2)) using 1
  ring

def onePrimitive(q:ℝ):ℝ:=centralPrimitive q+pairPrimitive (2*aHi) q+pairPrimitive (2*aLo) q
theorem one_jet(q:ℝ):HasDerivAt onePrimitive (oneReal q) q:=by
  unfold onePrimitive oneReal
  have H:2*aHi≠0:=by nlinarith [hiLo_pos.1,hiLo_pos.2]
  have L:2*aLo≠0:=by linarith [hiLo_pos.1]
  convert ((central_jet q).add (pair_jet H q)).add (pair_jet L q) using 1
  rw [rootU_eq,rootV_eq]

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_jet
