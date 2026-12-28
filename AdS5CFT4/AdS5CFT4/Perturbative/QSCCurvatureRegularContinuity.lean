import AdS5CFT4.Perturbative.QSCCurvatureWeak

/-! Genuine joint continuity of the six regularized NLO QSC integrand
terms on the original torus. Treat the six Laurent polynomial pieces
separately with nonvanishing circle denominators, rather than ask
elaboration to unfold the entire rational QSC contour expression. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Complex Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem regular_cont {X:Type*}[TopologicalSpace X]{i j a b x y:X→ℂ}
    (I:Continuous i)(J:Continuous j)(A:Continuous a)(B:Continuous b)
    (C:Continuous x)(D:Continuous y)(U:∀z,x z≠0)(V:∀z,y z≠0):
    Continuous (fun z=>regular (i z) (j z) (a z) (b z) (x z) (y z)):=by
  have c(n:ℂ):Continuous (fun _:X=>n):=continuous_const
  have C1:Continuous (fun z=>P1 (i z) (j z) (x z) (y z)):=by
    change Continuous ((8*i^2*(i+j)*(x^3-(x^2+1)*y)*(y^2-1))/(x^2*y^3))
    exact (((((c 8).mul (I.pow 2)).mul (I.add J)).mul ((C.pow 3).sub (((C.pow 2).add (c 1)).mul D))).mul
      ((D.pow 2).sub (c 1))).div ((C.pow 2).mul (D.pow 3))
      (fun z=>mul_ne_zero (pow_ne_zero _ (U z)) (pow_ne_zero _ (V z)))
  have C2:Continuous (fun z=>P2 (i z) (j z) (a z) (b z) (x z) (y z)):=by
    change Continuous ((8*a*b*(x^2*y^2-1)*(i*(x^4*y^2+1)-j*x^2*(y^2+1))*(y^2-1))/(x^3*y^3))
    exact ((((((c 8).mul A).mul B).mul (((C.pow 2).mul (D.pow 2)).sub (c 1))).mul
      ((I.mul (((C.pow 4).mul (D.pow 2)).add (c 1))).sub ((J.mul (C.pow 2)).mul ((D.pow 2).add (c 1))))).mul
      ((D.pow 2).sub (c 1))).div ((C.pow 3).mul (D.pow 3))
      (fun z=>mul_ne_zero (pow_ne_zero _ (U z)) (pow_ne_zero _ (V z)))
  have C3:Continuous (fun z=>P3 (i z) (j z) (b z) (x z) (y z)):=by
    change Continuous ((-4*b^2*x*(y^4-1)*(i*(2*x^2-1)-j)*(y^2-1))/y^3)
    exact ((((((c (-4)).mul (B.pow 2)).mul C).mul ((D.pow 4).sub (c 1))).mul
      ((I.mul (((c 2).mul (C.pow 2)).sub (c 1))).sub J)).mul ((D.pow 2).sub (c 1))).div
      (D.pow 3) (fun z=>pow_ne_zero _ (V z))
  have C4:Continuous (fun z=>P4 (i z) (b z) (x z) (y z)):=by
    change Continuous ((8*i^2*b*(2*(x^3-x)*(y^3+y)-2*x^2*(y^4+y^2+1)+y^4+4*y^2+1)*(y^2-1))/y^3)
    have T:Continuous (2*(x^3-x)*(y^3+y)-2*x^2*(y^4+y^2+1)+y^4+4*y^2+1):=
      ((((((c 2).mul ((C.pow 3).sub C)).mul ((D.pow 3).add D)).sub
      (((c 2).mul (C.pow 2)).mul (((D.pow 4).add (D.pow 2)).add (c 1)))).add (D.pow 4)).add
      ((c 4).mul (D.pow 2))).add (c 1)
    exact (((((c 8).mul (I.pow 2)).mul B).mul T).mul ((D.pow 2).sub (c 1))).div
      (D.pow 3) (fun z=>pow_ne_zero _ (V z))
  have C5:Continuous (fun z=>P5 (i z) (j z) (b z) (x z) (y z)):=by
    change Continuous ((-8*(i-j)*i*b*(x-y)*(x*y-1)*(y^2-1))/y^2)
    exact (((((((c (-8)).mul (I.sub J)).mul I).mul B).mul (C.sub D)).mul ((C.mul D).sub (c 1))).mul
      ((D.pow 2).sub (c 1))).div (D.pow 2) (fun z=>pow_ne_zero _ (V z))
  have C6:Continuous (fun z=>P6 (i z) (j z) (a z) (x z) (y z)):=by
    change Continuous ((-4*(i-j)*a^2*(x^2+1)*y*(y^2-1))/x)
    exact ((((((c (-4)).mul (I.sub J)).mul (A.pow 2)).mul ((C.pow 2).add (c 1))).mul D).mul
      ((D.pow 2).sub (c 1))).div C U
  exact ((((C1.add C2).add C3).add C4).add C5).add C6

theorem circle_cont:Continuous circle:=by unfold circle mode;fun_prop

#print axioms regular_cont
end AdS5CFT4.Perturbative.QSC.Curvature
