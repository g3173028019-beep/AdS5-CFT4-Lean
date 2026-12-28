import AdS5CFT4.Perturbative.NullPolygonWardDifferentiable
/-! Literal finite special conformal transformation on the
real dual-coordinate patch. Null constraints are preserved
exactly, not just along the tangent variation of the cusps.
Its logarithmic distance derivative agrees with the previously
proved pointwise infinitesimal generator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullPolygonWard
open Real Filter Set AdS5CFT4.Moduli
open scoped Topology

def canonNorm(x:Vec):ℝ:=minkowski4 x x
def den(b x:Vec)(t:ℝ):ℝ:=1-2*t*minkowski4 b x+t^2*canonNorm b*canonNorm x
def sct(b x:Vec)(t:ℝ):Vec:=fun i=>(x i-t*canonNorm x*b i)/den b x t

theorem norm_mix3(a c e:ℝ)(x y b:Vec):
    canonNorm (fun i=>a*x i+c*y i+e*b i)=
      a^2*canonNorm x+c^2*canonNorm y+e^2*canonNorm b+
      2*a*c*minkowski4 x y+2*a*e*minkowski4 b x+2*c*e*minkowski4 b y:=by
  simp [canonNorm,minkowski4,Fin.sum_univ_four];ring

theorem dist_read(x y:Vec):dist2 x y=canonNorm x+canonNorm y-2*minkowski4 x y:=by
  simp [dist2,canonNorm,minkowski4,Pi.sub_apply,Fin.sum_univ_four]
  ring

theorem finite_sct_distance(b x y:Vec)(t:ℝ)
    (X:den b x t≠0)(Y:den b y t≠0):
    dist2 (sct b x t) (sct b y t)=dist2 x y/(den b x t*den b y t):=by
  have E:sct b x t-sct b y t=
      fun i=>(den b x t)⁻¹*x i+(-(den b y t)⁻¹)*y i+
        (t*canonNorm y/den b y t-t*canonNorm x/den b x t)*b i:=by
    funext i
    simp only [sct,Pi.sub_apply]
    ring
  change canonNorm (sct b x t-sct b y t)=_
  rw [E,norm_mix3,dist_read]
  unfold den at X Y ⊢
  field_simp [X,Y] <;> ring

theorem finite_sct_null(b x y:Vec)(t:ℝ)(X:den b x t≠0)(Y:den b y t≠0)
    (N:dist2 x y=0):dist2 (sct b x t) (sct b y t)=0:=by
  rw [finite_sct_distance b x y t X Y,N,zero_div]

theorem den_jet(b x:Vec):HasDerivAt (den b x) (-2*minkowski4 b x) 0:=by
  have H:=(((hasDerivAt_id' (0:ℝ)).const_mul (-2*minkowski4 b x)).const_add 1).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (canonNorm b*canonNorm x))
  convert H using 1
  · funext t;unfold den;simp [Pi.add_apply,Pi.pow_apply,id_eq];ring
  · norm_num

theorem sct_log_jet(b x y:Vec)(N:dist2 x y≠0):
    HasDerivAt (fun t=>log (dist2 (sct b x t) (sct b y t)))
      (2*(minkowski4 b x+minkowski4 b y)) 0:=by
  have X:den b x 0=1:=by simp [den]
  have Y:den b y 0=1:=by simp [den]
  have DX:=den_jet b x
  have DY:=den_jet b y
  have EX:∀ᶠ t in 𝓝 (0:ℝ),den b x t≠0:=DX.continuousAt.eventually_ne (by rw [X];norm_num)
  have EY:∀ᶠ t in 𝓝 (0:ℝ),den b y t≠0:=DY.continuousAt.eventually_ne (by rw [Y];norm_num)
  have H:=((hasDerivAt_const (0:ℝ) (dist2 x y)).div (DX.mul DY)
    (by simp [Pi.mul_apply,X,Y])).log (by simpa [Pi.mul_apply,Pi.div_apply,X,Y] using N)
  have T:=H.congr_of_eventuallyEq (by
    filter_upwards [EX,EY] with t Xt Yt
    exact congrArg log (finite_sct_distance b x y t Xt Yt))
  convert T using 1
  simp only [Pi.mul_apply,Pi.div_apply,X,Y]
  norm_num
  field_simp [N] <;> ring

#print axioms finite_sct_null
#print axioms sct_log_jet
end AdS5CFT4.Perturbative.NullPolygonWard
