import AdS5CFT4.Moduli.D3MultiScalarMaximum
/-! Actual six-dimensional Green barriers of the same multicentre
source positions, plus strict positive Laplace perturbation.
No assumed removable-singularity theorem at D3 throats. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.StaticScalar
open Real Set Filter Finset
open scoped Topology BigOperators

def barrier {K:ℕ}(P:Fin K→D3Transverse)(y:D3Transverse):ℝ:=multiWarp 0 P (fun _=>1) y

theorem barrier_jets {K:ℕ}(P:Fin K→D3Transverse):
    Jets (regular P) (barrier P) (grad P (fun _=>1)) (hess P (fun _=>1)):=by
  constructor
  · intro y hy i
    exact d_warp 0 P (fun _=>1) y (fun j e=>hy ⟨j,e.symm⟩) i
  · intro y hy i j
    exact d_grad P (fun _=>1) y (fun k e=>hy ⟨k,e.symm⟩) i j

theorem barrier_flat {K:ℕ}(P:Fin K→D3Transverse){y:D3Transverse}(hy:y∈regular P):
    lap (hess P (fun _=>1)) y=0:=zero_hess_trace P (fun _=>1) y (fun j e=>hy ⟨j,e.symm⟩)

theorem barrier_nonnegative {K:ℕ}(P:Fin K→D3Transverse)(y:D3Transverse):0≤barrier P y:=by
  unfold barrier multiWarp
  positivity

theorem barrier_dominates {K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(y:D3Transverse):
    1/‖y-P j‖^4≤barrier P y:=by
  unfold barrier multiWarp
  rw [zero_add]
  change 1/‖y-P j‖^4≤∑k:Fin K,1/‖y-P k‖^4
  exact single_le_sum (f:=fun k:Fin K=>1/‖y-P k‖^4) (fun k hk=>by positivity) (mem_univ j)

theorem barrier_cont {K:ℕ}(P:Fin K→D3Transverse):ContinuousOn (barrier P) (regular P):=by
  unfold barrier multiWarp
  apply ContinuousOn.const_add
  apply continuousOn_finsetSum
  intro j hj
  have D:Continuous (fun y:D3Transverse=>‖y-P j‖^4):=by fun_prop
  have N:∀y∈regular P,‖y-P j‖^4≠0:=fun y hy=>pow_ne_zero 4 (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (fun e=>hy ⟨j,e.symm⟩)))
  exact continuousOn_const.div D.continuousOn N

def normGrad(y:D3Transverse)(i:Fin 6):ℝ:=2*y i
def normHess(_y:D3Transverse)(i j:Fin 6):ℝ:=if i=j then 2 else 0
theorem norm_jets(Ω:Set D3Transverse):Jets Ω transverseSq normGrad normHess:=by
  constructor
  · intro y hy i;simpa [normGrad,dot_axis] using sq_directional y (transverseAxis i)
  · intro y hy i j
    unfold normGrad normHess
    have h:HasDerivAt (fun t:ℝ=>((y+t•transverseAxis j) i)) (if i=j then 1 else 0) 0:=by
      convert ((hasDerivAt_id' (0:ℝ)).mul_const (transverseAxis j i)).const_add (y i) using 1 <;>
        simp [transverseAxis,PiLp.add_apply,PiLp.smul_apply,add_comm]
    convert h.const_mul 2 using 1
    split_ifs <;>ring

theorem norm_lap(y:D3Transverse):lap normHess y=12:=by norm_num [lap,normHess]

def penalized {K:ℕ}(P:Fin K→D3Transverse)(f:D3Transverse→ℝ)(ε δ R:ℝ)(y:D3Transverse):ℝ:=
    f y+(-ε)*barrier P y+δ*transverseSq y+(-ε-δ*R^2)

def penGrad {K:ℕ}(P:Fin K→D3Transverse)(d:Grad)(ε δ:ℝ):Grad:=
    fun y i=>d y i+(-ε)*grad P (fun _=>1) y i+δ*normGrad y i

def penHess {K:ℕ}(P:Fin K→D3Transverse)(D:Hess)(ε δ:ℝ):Hess:=
    fun y i j=>D y i j+(-ε)*hess P (fun _=>1) y i j+δ*normHess y i j

theorem penalized_jets {K:ℕ}(P:Fin K→D3Transverse){f:D3Transverse→ℝ}{d:Grad}{D:Hess}
    (A:Jets (regular P) f d D)(ε δ R:ℝ):
    Jets (regular P) (penalized P f ε δ R) (penGrad P d ε δ) (penHess P D ε δ):=by
  unfold penalized penGrad penHess
  simpa only [add_zero] using (((A.add ((barrier_jets P).scale (-ε))).add
    ((norm_jets (regular P)).scale δ)).add (Jets.const (regular P) (-ε-δ*R^2)))

theorem penalized_laplacian {K:ℕ}(P:Fin K→D3Transverse)(D:Hess)(ε δ:ℝ)
    {y:D3Transverse}(hy:y∈regular P)(h:lap D y=0):
    lap (penHess P D ε δ) y=12*δ:=by
  simp only [lap,penHess,sum_add_distrib,←mul_sum]
  change lap D y+(-ε)*lap (hess P (fun _=>1)) y+δ*lap normHess y=_
  rw [h,barrier_flat P hy,norm_lap]
  ring

theorem penalized_cont {K:ℕ}(P:Fin K→D3Transverse){f:D3Transverse→ℝ}
    (A:ContinuousOn f (regular P))(ε δ R:ℝ):ContinuousOn (penalized P f ε δ R) (regular P):=by
  have N:Continuous transverseSq:=by
    rw [show transverseSq=(fun y=>‖y‖^2) from funext transverseSq_norm]
    fun_prop
  unfold penalized
  exact ((A.add ((barrier_cont P).const_mul (-ε))).add (N.continuousOn.const_mul δ)).add
    continuousOn_const

theorem penalized_formula {K:ℕ}(P:Fin K→D3Transverse)(f:D3Transverse→ℝ)(ε δ R:ℝ)(y:D3Transverse):
    penalized P f ε δ R y=f y-ε*(1+barrier P y)+δ*(‖y‖^2-R^2):=by
  unfold penalized
  rw [transverseSq_norm];ring

#print axioms barrier_jets
#print axioms barrier_dominates
#print axioms barrier_cont
#print axioms penalized_jets
#print axioms penalized_laplacian
end AdS5CFT4.Moduli.Multi.StaticScalar
