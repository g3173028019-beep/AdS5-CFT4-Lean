import AdS5CFT4.Moduli.RetardedStringCurrent
/-! The target-space currents are the actual first variation of the
Lorentzian square-root determinant in all ten independent worldsheet
tangent components at once. No assumed null constraint on the variation
and no differentiation of an on-shell area after imposing the ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.RetardedString
open Matrix Finset
abbrev Tang:=V×ℝ
def flat(U V:Tang):ℝ:=minkowski4 U.1 V.1+U.2*V.2
def pair0(X:Trajectory)(s z:ℝ):Tang:=(timeTan X s z,0)
def pair1(X:Trajectory)(s:ℝ):Tang:=(X.u s,1)
def actionDensity(T L z:ℝ)(U V:Tang):ℝ:=
  -T*Real.sqrt (-((f L z)^2)*(flat U U*flat V V-(flat U V)^2))
theorem flat_comm(A B:Tang):flat A B=flat B A:=by rw [flat,flat,symmetric A.1];ring
theorem flat_add(A B C:Tang)(t:ℝ):flat (A+t • B) C=flat A C+t*flat B C:=by
  change minkowski4 (A.1+t • B.1) C.1+(A.2+t*B.2)*C.2=_
  rw [affine_left];unfold flat;ring
theorem flat_curve(A B P Q:Tang):
    HasDerivAt (fun t:ℝ↦flat (A+t • P) (B+t • Q)) (flat P B+flat A Q) 0:=by
  have d:(fun t:ℝ↦flat (A+t • P) (B+t • Q))=
    fun t↦flat A B+t*flat A Q+t*(flat P B+t*flat P Q):=by
    funext t;rw [flat_add,flat_comm A,flat_add,flat_comm P,flat_add,flat_comm B A,flat_comm Q A,flat_comm B P,flat_comm Q P]
  rw [d];convert (((hasDerivAt_id (0:ℝ)).mul_const (flat A Q)).const_add (flat A B)).add
    ((hasDerivAt_id 0).mul (((hasDerivAt_id 0).mul_const (flat P Q)).const_add (flat P B))) using 1
  · funext x;simp only [Pi.add_apply,Pi.mul_apply,id_eq] <;> ring
  · simp [add_comm]
theorem calc_variation {A B C:ℝ→ℝ}{H dA dB dC T f:ℝ}(pos:0<f)
    (a:HasDerivAt A dA 0)(b:HasDerivAt B dB 0)(c:HasDerivAt C dC 0)
    (baseA:A 0=H)(baseB:B 0= -1)(baseC:C 0=0):
    HasDerivAt (fun t↦ -T*Real.sqrt (-(f^2)*(A t*C t-B t^2))) (T*f/2*(H*dC+2*dB)) 0:=by
  have D:=((a.mul c).sub (b.pow 2)).const_mul (-(f^2))
  have inside:-(f^2)*(A 0*C 0-B 0^2)=f^2:=by rw [baseB,baseC];ring
  have ne:-(f^2)*((A*C-B^2) 0)≠0:=by change -(f^2)*(A 0*C 0-B 0^2)≠0;rw [inside];positivity
  convert (D.sqrt ne).const_mul (-T) using 1
  change _= -T*((-(f^2)*(dA*C 0+A 0*dC-(2*(B 0)^1*dB)))/(2*Real.sqrt (-(f^2)*(A 0*C 0-B 0^2))))
  rw [inside,Real.sqrt_sq pos.le,baseA,baseB,baseC];field_simp;ring
def fluxPair(L:ℝ)(X:Trajectory)(s z:ℝ)(a:Fin 2)(Q:Tang):ℝ:=
  f L z*∑j:Fin 2,density L X s z a j*flat (plane X s z j,depth j) Q
theorem canonical_variation{L z:ℝ}(hL:0<L)(hz:0<z)(T:ℝ)(X:Trajectory)(s:ℝ)(P Q:Tang):
    HasDerivAt (fun t:ℝ↦actionDensity T L z (pair0 X s z+t • P) (pair1 X s+t • Q))
      (-T*(fluxPair L X s z 0 P+fluxPair L X s z 1 Q)) 0:=by
  let U:=pair0 X s z;let V:=pair1 X s
  have C:flat V V=0:=by simp [V,pair1,flat,X.proper]
  have B:flat U V= -1:=by simp [U,V,pair0,pair1,flat,cross_time]
  have A:flat U U= -1+z^2*acc2 X s:=by simp [U,pair0,flat,norm_time]
  have hf:0<f L z:=by unfold f;positivity
  have it:=calc_variation (T:=T) hf (flat_curve U U P P) (flat_curve U V P Q) (flat_curve V V Q Q)
    (by simpa using A) (by simpa using B) (by simpa using C)
  convert it using 1
  · rfl
  · unfold fluxPair;rw [density_actual hL hz];simp [Fin.sum_univ_two,plane,depth,U,V,pair0,pair1,flat_comm Q (X.u s,1),
    flat_comm P (X.u s,1)];ring
#print axioms canonical_variation
end AdS5CFT4.Moduli.RetardedString
