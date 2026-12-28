import Mathlib
/-! # Regular Cartesian chart at the maximal S⁵ giant
Use the actual six-real unit sphere embedding
(x,y,√(1−x²−y²) u), u∈S³, centered at the collapsed azimuthal
plane x=y=0. The previous interior squared-radius coordinate is
singular there. Prove actual coordinate derivatives, mixed
tangent orthogonality and full 4×4 Lorentzian induced Gram in
this regular chart. L=1, static global AdS time, no worldvolume
gauge field, and later restore the quantized D3 factor N.
-/
noncomputable section
open Real Finset Matrix
open scoped BigOperators
namespace AdS5CFT4.Localization.MaximalGiantCartesian

abbrev V4:=Fin 4→ℝ
abbrev V6:=(Fin 2⊕Fin 4)→ℝ
def dot4(u v:V4):ℝ:=∑i,u i*v i
def dot6(u v:V6):ℝ:=∑i,u i*v i
def square(x y:ℝ):ℝ:=x^2+y^2
def radiusSq(x y:ℝ):ℝ:=1-square x y
def radialDot(x y vx vy:ℝ):ℝ:=x*vx+y*vy
def angular(x y vx vy:ℝ):ℝ:=x*vy-y*vx
def body(x y:ℝ)(u:V4):V6:=Sum.elim ![x,y] (fun i↦sqrt (radiusSq x y)*u i)
def velocity(x y vx vy:ℝ)(u:V4):V6:=
  Sum.elim ![vx,vy] (fun i↦(-radialDot x y vx vy/sqrt (radiusSq x y))*u i)
def tangent(x y:ℝ)(v:V4):V6:=Sum.elim (fun _↦0) (fun i↦sqrt (radiusSq x y)*v i)

theorem onSphere{x y:ℝ}(S:0<radiusSq x y)(u:V4)(U:dot4 u u=1):
    dot6 (body x y u) (body x y u)=1:=by
  unfold dot6 body
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_two,
    show (![x,y]:Fin 2→ℝ) 0=x from rfl,show (![x,y]:Fin 2→ℝ) 1=y from rfl]
  have E:(∑i:Fin 4,sqrt (radiusSq x y)*u i*(sqrt (radiusSq x y)*u i))=
      (sqrt (radiusSq x y))^2*dot4 u u:=by
    unfold dot4
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [E,U,mul_one,sq_sqrt S.le]
  unfold radiusSq square
  ring

theorem radiusJet{x y:ℝ}(S:0<radiusSq x y)(vx vy:ℝ):
    HasDerivAt (fun t:ℝ↦sqrt (radiusSq (x+t*vx) (y+t*vy)))
      (-radialDot x y vx vy/sqrt (radiusSq x y)) 0:=by
  have X:=((hasDerivAt_id' (0:ℝ)).mul_const vx).const_add x
  have Y:=((hasDerivAt_id' (0:ℝ)).mul_const vy).const_add y
  have D:HasDerivAt (fun t:ℝ↦radiusSq (x+t*vx) (y+t*vy)) (-2*radialDot x y vx vy) 0:=by
    convert (((X.pow 2).add (Y.pow 2)).const_sub 1) using 1
    · rfl
    · unfold radialDot
      simp
      ring
  have E:=D.sqrt (by simpa using S.ne')
  convert E using 1
  simp only [zero_mul,add_zero]
  field_simp [(sqrt_pos.mpr S).ne']
  <;>ring

theorem actual_velocity{x y:ℝ}(S:0<radiusSq x y)(vx vy:ℝ)(u:V4)(i:Fin 2⊕Fin 4):
    HasDerivAt (fun t:ℝ↦body (x+t*vx) (y+t*vy) u i) (velocity x y vx vy u i) 0:=by
  rcases i with i|i
  · fin_cases i
    · simpa [body,velocity] using ((hasDerivAt_id' (0:ℝ)).mul_const vx).const_add x
    · simpa [body,velocity] using ((hasDerivAt_id' (0:ℝ)).mul_const vy).const_add y
  · exact (radiusJet S vx vy).mul_const (u i)

theorem actual_angular_tangent(x y:ℝ)(u v:V4)(i:Fin 2⊕Fin 4):
    HasDerivAt (fun t:ℝ↦body x y (fun j↦u j+t*v j) i) (tangent x y v i) 0:=by
  rcases i with i|i
  · exact hasDerivAt_const _ _
  · simpa [body,tangent] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (u i)).const_mul (sqrt (radiusSq x y))

def greatCircle(u v:V4)(t:ℝ):V4:=fun i↦cos t*u i+sin t*v i
theorem greatCircle_unit(u v:V4)(U:dot4 u u=1)(V:dot4 v v=1)(H:dot4 u v=0)(t:ℝ):
    dot4 (greatCircle u v t) (greatCircle u v t)=1:=by
  have E:dot4 (greatCircle u v t) (greatCircle u v t)=cos t^2*dot4 u u+
      2*cos t*sin t*dot4 u v+sin t^2*dot4 v v:=by
    unfold dot4 greatCircle
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [E,U,V,H,mul_zero,add_zero,mul_one,mul_one,add_comm,Real.sin_sq_add_cos_sq]
theorem actual_greatCircle_tangent(x y:ℝ)(u v:V4)(i:Fin 2⊕Fin 4):
    HasDerivAt (fun t:ℝ↦body x y (greatCircle u v t) i) (tangent x y v i) 0:=by
  rcases i with i|i
  · exact hasDerivAt_const _ _
  · have D:=((Real.hasDerivAt_cos 0).mul_const (u i)).add ((Real.hasDerivAt_sin 0).mul_const (v i))
    have E:=D.const_mul (sqrt (radiusSq x y))
    simpa [body,tangent,greatCircle] using E

theorem angular_gram{x y:ℝ}(S:0<radiusSq x y)(u v:V4):
    dot6 (tangent x y u) (tangent x y v)=radiusSq x y*dot4 u v:=by
  unfold dot6 tangent
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,zero_add]
  rw [show (∑i:Fin 4,sqrt (radiusSq x y)*u i*(sqrt (radiusSq x y)*v i))=
      (sqrt (radiusSq x y))^2*dot4 u v by
      unfold dot4
      rw [mul_sum]
      apply sum_congr rfl;intro i _;ring,
    sq_sqrt S.le]

theorem mixed_gram(x y vx vy:ℝ)(u v:V4)(U:dot4 u v=0):
    dot6 (velocity x y vx vy u) (tangent x y v)=0:=by
  unfold dot6 velocity tangent
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,zero_add]
  have E:(∑i:Fin 4,(-radialDot x y vx vy/sqrt (radiusSq x y))*u i*(sqrt (radiusSq x y)*v i))=
      ((-radialDot x y vx vy/sqrt (radiusSq x y))*sqrt (radiusSq x y))*dot4 u v:=by
    unfold dot4;rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [E,U,mul_zero]

theorem time_gram{x y:ℝ}(S:0<radiusSq x y)(vx vy:ℝ)(u:V4)(U:dot4 u u=1):
    dot6 (velocity x y vx vy u) (velocity x y vx vy u)=
      square vx vy+(radialDot x y vx vy)^2/radiusSq x y:=by
  unfold dot6 velocity
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_two,show (![vx,vy]:Fin 2→ℝ) 0=vx from rfl,show (![vx,vy]:Fin 2→ℝ) 1=vy from rfl]
  have E:(∑i:Fin 4,(-radialDot x y vx vy/sqrt (radiusSq x y))*u i*
      ((-radialDot x y vx vy/sqrt (radiusSq x y))*u i))=
      (-radialDot x y vx vy/sqrt (radiusSq x y))^2*dot4 u u:=by
    unfold dot4;rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [E,U,mul_one,div_pow,neg_sq,sq_sqrt S.le]
  unfold square
  ring

def actualMetric(x y vx vy:ℝ)(u:V4)(e:Fin 3→V4):Matrix (Fin 1⊕Fin 3) (Fin 1⊕Fin 3) ℝ:=
  Matrix.fromBlocks
    (fun _ _↦ -1+dot6 (velocity x y vx vy u) (velocity x y vx vy u))
    (fun _ j↦dot6 (velocity x y vx vy u) (tangent x y (e j)))
    (fun i _↦dot6 (tangent x y (e i)) (velocity x y vx vy u))
    (fun i j↦dot6 (tangent x y (e i)) (tangent x y (e j)))
def timeFactor(x y vx vy:ℝ):ℝ:=1-square vx vy-(radialDot x y vx vy)^2/radiusSq x y
theorem actual_metric_det{x y:ℝ}(S:0<radiusSq x y)(vx vy:ℝ)(u:V4)(U:dot4 u u=1)
    (e:Fin 3→V4)(E:∀i j,dot4 (e i) (e j)= (1:Matrix (Fin 3) (Fin 3) ℝ) i j)
    (T:∀i,dot4 u (e i)=0):
    -(actualMetric x y vx vy u e).det=timeFactor x y vx vy*(radiusSq x y)^3:=by
  have A:actualMetric x y vx vy u e=Matrix.fromBlocks
      (!![-timeFactor x y vx vy]) 0 0
      (radiusSq x y • (1:Matrix (Fin 3) (Fin 3) ℝ)):=by
    unfold actualMetric
    congr 1
    · ext i j
      fin_cases i
      fin_cases j
      change -1+dot6 (velocity x y vx vy u) (velocity x y vx vy u) = -timeFactor x y vx vy
      rw [time_gram S vx vy u U]
      unfold timeFactor
      ring
    · ext i j
      exact mixed_gram x y vx vy u (e j) (T j)
    · ext i j
      have C:dot6 (tangent x y (e i)) (velocity x y vx vy u)=dot6 (velocity x y vx vy u) (tangent x y (e i)):=by
        unfold dot6
        apply sum_congr rfl;intro k _;ring
      change dot6 (tangent x y (e i)) (velocity x y vx vy u)=0
      rw [C,mixed_gram x y vx vy u (e i) (T i)]
    · ext i j
      rw [angular_gram S,E]
      rfl
  rw [A,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_one,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]
  change -((-timeFactor x y vx vy)*(radiusSq x y)^3)=_
  ring
def regularDBI(x y vx vy:ℝ):ℝ:= -radiusSq x y*sqrt (radiusSq x y)*sqrt (timeFactor x y vx vy)
theorem true_DBI{x y:ℝ}(S:0<radiusSq x y)(vx vy:ℝ)(u:V4)(U:dot4 u u=1)
    (e:Fin 3→V4)(E:∀i j,dot4 (e i) (e j)=(1:Matrix (Fin 3) (Fin 3) ℝ) i j)
    (T:∀i,dot4 u (e i)=0)(B:0≤timeFactor x y vx vy):
    -sqrt (-(actualMetric x y vx vy u e).det)=regularDBI x y vx vy:=by
  rw [actual_metric_det S vx vy u U e E T,sqrt_mul B,show (radiusSq x y)^3=(radiusSq x y)^2*radiusSq x y by ring,sqrt_mul (sq_nonneg _),sqrt_sq S.le]
  unfold regularDBI
  ring
#print axioms actual_velocity
#print axioms actual_metric_det
#print axioms true_DBI
end AdS5CFT4.Localization.MaximalGiantCartesian
