import AdS5CFT4.Localization.AGTVacuumGaussian
/-! Okuda--Pestun Eq.(10), genuine weight-s holomorphic Verlinde
shift at the physical weight-one insertion. Write a=ip and
remove the common η factor from both physical wave functions.
The original complex overlap is over real p, with shifted
argument p+is in the holomorphic wave ONLY. The identification
of this operator as a magnetic insertion (including screened
weights in the spin representation) is an AGT physical input. -/
noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.AGT

def tau(x y:ℝ):ℂ:=(x:ℂ)+I*(y:ℂ)
def wave(x y:ℝ)(a:ℂ):ℂ:=a*Complex.exp (2*Real.pi*I*tau x y*a^2)
def overlap(x y s:ℝ):ℂ:=∫p:ℝ,conj (wave x y (p:ℂ))*wave x y ((p:ℂ)+I*(s:ℂ))
def linSource(x y s:ℝ):ℂ:=-4*Real.pi*(s:ℂ)*tau x y
def constantSource(x y s:ℝ):ℂ:=-2*Real.pi*I*tau x y*(s:ℂ)^2
lemma wave_expansion(x y s p:ℝ):
    conj (wave x y (p:ℂ))*wave x y ((p:ℂ)+I*(s:ℂ))=
      Complex.exp (constantSource x y s)*(Real.exp (-(4*Real.pi*y)*p^2):ℂ)*
      (((p:ℂ)^2+I*(s:ℂ)*(p:ℂ))*Complex.exp (linSource x y s*(p:ℂ))) :=by
  unfold wave constantSource linSource
  rw [map_mul,←Complex.exp_conj,Complex.conj_ofReal]
  rw [Complex.ofReal_exp]
  have E:conj (2*(Real.pi:ℂ)*I*tau x y*(p:ℂ)^2)+
      2*(Real.pi:ℂ)*I*tau x y*((p:ℂ)+I*(s:ℂ))^2 =
      -2*(Real.pi:ℂ)*I*tau x y*(s:ℂ)^2+ (-(4*Real.pi*y)*p^2:ℝ)+
      (-4*(Real.pi:ℂ)*(s:ℂ)*tau x y)*(p:ℂ):=by
    unfold tau
    simp only [map_mul,map_add,map_pow,map_ofNat,Complex.conj_I,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring_nf
    rw [show I^3=-I by rw [pow_succ,I_sq];ring,show I^4=1 by norm_num [pow_succ,I_sq]]
    ring_nf <;> simp only [I_sq] <;> ring
  rw [show (p:ℂ)*Complex.exp (conj (2*(Real.pi:ℂ)*I*tau x y*(p:ℂ)^2))*
      (((p:ℂ)+I*(s:ℂ))*Complex.exp (2*(Real.pi:ℂ)*I*tau x y*((p:ℂ)+I*(s:ℂ))^2))=
      ((p:ℂ)*((p:ℂ)+I*(s:ℂ)))*Complex.exp (conj (2*(Real.pi:ℂ)*I*tau x y*(p:ℂ)^2)+
       2*(Real.pi:ℂ)*I*tau x y*((p:ℂ)+I*(s:ℂ))^2) by rw [Complex.exp_add];ring]
  rw [E,Complex.exp_add,Complex.exp_add]
  ring
theorem actual_overlap{x y s:ℝ}(Y:0<y):
    overlap x y s=Complex.exp (constantSource x y s)*
      (Real.sqrt (2*Real.pi*(MagneticCircle.v y:ℝ)):ℂ)*
        stdShift (width y) (linSource x y s) (I*(s:ℂ)):=by
  unfold overlap
  simp_rw [wave_expansion]
  have E(p:ℝ):Complex.exp (constantSource x y s)*(Real.exp (-(4*Real.pi*y)*p^2):ℂ)*
      (((p:ℂ)^2+I*(s:ℂ)*(p:ℂ))*Complex.exp (linSource x y s*(p:ℂ))) =
      Complex.exp (constantSource x y s)*((Real.exp (-(4*Real.pi*y)*p^2):ℂ)*
      (((p:ℂ)^2+I*(s:ℂ)*(p:ℂ))*Complex.exp (linSource x y s*(p:ℂ)))):=by ring
  simp_rw [E]
  rw [integral_const_mul,real_contour_transport Y _ (by fun_prop)]
  unfold stdShift
  push_cast
  ring
#print axioms actual_overlap
end AdS5CFT4.Localization.AGT
