import AdS5CFT4.Moduli.CoulombRInertia

/-! A selected broken internal generator coupled to an external
classical R-symmetry connection on the original Coulomb branch.
Real Fourier quadratures at a nonzero Euclidean momentum k; factors
of i in complex Fourier conventions are removed by pairing the
cosine/sine quadratures. This is the actual quadratic classical
Goldstone response, not an interacting nonperturbative correlator. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombR
open Real Matrix Finset
open scoped BigOperators

theorem local_phase_jet {N:ℕ}(A:RGen)(x:Positions N){θ:ℝ→ℝ}{d p:ℝ}
    (h:HasDerivAt θ d p)(h0:θ p=0)(I:Fin 6)(a b:Fin N):
    HasDerivAt (fun u=>rotatedVacuum A x (θ u) I a b)
      ((d:ℂ)*tangent A x I a b) p:=by
  have J:=actual_tangent A x I a b
  rw [←h0] at J
  simpa [Function.comp_def,Complex.real_smul,mul_comm] using J.scomp p h

theorem covariant_phase_jet {N:ℕ}(A:RGen)(x:Positions N)(d s:ℝ)(I:Fin 6):
    coupledJet A x d s I=(d:ℂ)•tangent A x I-(s:ℂ)•tangent A x I:=by
  ext a b
  by_cases h:a=b
  · subst b
    simp [coupledJet,tangent,diagonalScalars,scalePositions,Complex.ofReal_mul,
      Complex.ofReal_sub,Matrix.smul_apply,smul_eq_mul]
    ring
  · simp [coupledJet,tangent,diagonalScalars,scalePositions,Matrix.diagonal_apply_ne _ h]

abbrev V:=Fin 4→ℝ
def dot4 (u v:V):ℝ:=∑i,u i*v i
def kSquared (k:V):ℝ:=dot4 k k
def phaseEnergy (f:ℝ)(k b:V)(θ:ℝ):ℝ:=
    f/2*∑i,(k i*θ-b i)^2

def actualEnergy {N:ℕ}(g:ℝ)(A:RGen)(x:Positions N)(k b:V)(θ:ℝ):ℝ:=
    ∑μ,(∑I,(((coupledJet A x (k μ*θ) (b μ) I)ᴴ*
      (coupledJet A x (k μ*θ) (b μ) I)).trace).re)/(2*g^2)

theorem actual_quadratic {N:ℕ}(g:ℝ)(A:RGen)(x:Positions N)(k b:V)(θ:ℝ):
    actualEnergy g A x k b θ=phaseEnergy (inertia g x A A) k b θ:=by
  unfold actualEnergy phaseEnergy
  simp_rw [coupled_trace,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem kSquared_pos {k:V}(hk:k≠0):0<kSquared k:=by
  have non:0≤kSquared k:=by unfold kSquared dot4; exact sum_nonneg fun _ _=>mul_self_nonneg _
  by_contra! H
  have Z:kSquared k=0:=le_antisymm H non
  apply hk
  ext i
  have E: k i*k i=0:=(sum_eq_zero_iff_of_nonneg
      (fun j (_:j∈univ)=>mul_self_nonneg (k j))).mp Z i (mem_univ _)
  rcases mul_eq_zero.mp E with h|h <;>exact h

def optimalPhase(k b:V):ℝ:=dot4 k b/kSquared k
def transverse(k b:V):V:=fun i=>b i-k i*optimalPhase k b
def effective(f:ℝ)(k b:V):ℝ:=phaseEnergy f k b (optimalPhase k b)

theorem transverse_Ward {k:V}(hk:k≠0)(b:V):
    dot4 k (transverse k b)=0:=by
  unfold transverse dot4 optimalPhase
  simp_rw [mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul]
  change dot4 k b-kSquared k*(dot4 k b/kSquared k)=0
  field_simp [(kSquared_pos hk).ne'] <;>ring

theorem energy_completed {k:V}(hk:k≠0)(f:ℝ)(b:V)(θ:ℝ):
    phaseEnergy f k b θ=effective f k b+f/2*kSquared k*(θ-optimalPhase k b)^2:=by
  have Z:=transverse_Ward hk b
  unfold dot4 transverse at Z
  have E(i:Fin 4):(k i*θ-b i)^2=(k i*optimalPhase k b-b i)^2+
      (k i*k i)*(θ-optimalPhase k b)^2-
      2*(θ-optimalPhase k b)*(k i*(b i-k i*optimalPhase k b)):=by ring
  unfold effective phaseEnergy kSquared dot4
  simp_rw [E,sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,Z,mul_zero,sub_zero]
  -- avoid repeating the square expansion on the optical term
  ring

theorem actual_minimum {N:ℕ}(g:ℝ)(x:Positions N)(A:RGen){k:V}(hk:k≠0)(b:V)(θ:ℝ):
    actualEnergy g A x k b (optimalPhase k b)≤actualEnergy g A x k b θ:=by
  rw [actual_quadratic,actual_quadratic]
  change effective (inertia g x A A) k b≤phaseEnergy (inertia g x A A) k b θ
  rw [energy_completed hk]
  have :0 ≤ inertia g x A A/2*kSquared k*(θ-optimalPhase k b)^2:=
    mul_nonneg (mul_nonneg (by positivity [inertia_nonneg g x A]) (kSquared_pos hk).le) (sq_nonneg _)
  exact le_add_of_nonneg_right this

theorem unique_phase_if_broken {k:V}(hk:k≠0){f:ℝ}(fp:0<f)(b:V)(θ:ℝ):
    phaseEnergy f k b θ=effective f k b ↔ θ=optimalPhase k b:=by
  rw [energy_completed hk]
  constructor
  · intro h
    have Z:f/2*kSquared k*(θ-optimalPhase k b)^2=0:=by linarith
    have Z1: (θ-optimalPhase k b)^2=0:=(mul_eq_zero.mp Z).resolve_left
      (mul_ne_zero (by positivity) (kSquared_pos hk).ne')
    apply sub_eq_zero.mp
    by_contra h
    exact (pow_ne_zero 2 h) Z1
  · intro h
    simp [h]

theorem transverse_linear {k:V}(hk:k≠0)(b c:V)(t:ℝ)(i:Fin 4):
    transverse k (fun j=>b j+t*c j) i=transverse k b i+t*transverse k c i:=by
  unfold transverse optimalPhase dot4
  simp_rw [mul_add,←mul_assoc,sum_add_distrib,show ∀j:Fin 4,k j*t*c j=t*(k j*c j) by intro j;ring,←mul_sum]
  ring

theorem effective_derivative {k:V}(hk:k≠0)(f:ℝ)(b c:V):
    HasDerivAt (fun t=>effective f k (fun i=>b i+t*c i))
      (f*dot4 (transverse k b) c) 0:=by
  have E(B:V):effective f k B=f/2*∑i,(transverse k B i)^2:=by
    unfold effective phaseEnergy transverse
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have J(i:Fin 4):HasDerivAt (fun t:ℝ=>(transverse k b i+t*transverse k c i)^2)
      (2*(transverse k b i)*transverse k c i) 0:=by
    convert ((((hasDerivAt_id (0:ℝ)).mul_const (transverse k c i)).const_add
      (transverse k b i)).pow 2) using 1
    · funext t; simp <;> ring
    · simp <;> ring
  have D:=((HasDerivAt.fun_sum (u:=univ) (fun i _=>J i)).const_mul (f/2))
  convert D using 1
  · funext t
    simp only [E,transverse_linear hk]
  · unfold dot4
    have Z:∑i,transverse k b i*k i=0:=by
      simpa [dot4,mul_comm] using transverse_Ward hk b
    simp_rw [show ∀i:Fin 4,2*transverse k b i*transverse k c i=
      2*(transverse k b i*c i-(transverse k b i*k i)*optimalPhase k c) by
        intro i; unfold transverse;ring,←mul_sum,sum_sub_distrib,←sum_mul,Z,zero_mul,sub_zero]
    ring

def responseTensor(f:ℝ)(k:V):Matrix (Fin 4) (Fin 4) ℝ:=
   fun i j=>f*((if i=j then 1 else 0)-k i*k j/kSquared k)

theorem exact_tensor (f:ℝ)(k b:V)(i:Fin 4):
    (responseTensor f k).mulVec b i=f*transverse k b i:=by
  unfold responseTensor transverse optimalPhase Matrix.mulVec dotProduct dot4
  have E:∑j:Fin 4,(if i=j then (1:ℝ) else 0)*b j=b i:=by simp
  calc
    _=∑j:Fin 4,f*((if i=j then 1 else 0)*b j-(k i/kSquared k)*(k j*b j)):=by
      apply sum_congr rfl
      intro j _
      ring
    _=_:=by rw [←mul_sum,sum_sub_distrib,←mul_sum,E];ring

theorem transverse_response {k:V}(hk:k≠0)(f:ℝ)(b:V):
    dot4 k ((responseTensor f k).mulVec b)=0:=by
  unfold dot4
  simp_rw [exact_tensor,show ∀i:Fin 4,k i*(f*transverse k b i)=f*(k i*transverse k b i) by intro i;ring,←mul_sum]
  exact mul_eq_zero_of_right f (transverse_Ward hk b)

#print axioms actual_quadratic
#print axioms energy_completed
#print axioms unique_phase_if_broken
#print axioms effective_derivative
#print axioms transverse_response
end AdS5CFT4.Moduli.CoulombR
