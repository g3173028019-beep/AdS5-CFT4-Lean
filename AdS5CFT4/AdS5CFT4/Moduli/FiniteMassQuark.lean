import AdS5CFT4.Moduli.RetardedRadiation
/-! Finite radial endpoint of the retarded string. Its actual Minkowski
proper time is no longer the auxiliary retarded proper time. The
applied four-force is computed from the canonical string flux delivered
per unit of that new proper time. Inverting this map gives the dressed
momentum, the nonlinear radiated rate and the genuine bound on force. -/
noncomputable section
namespace AdS5CFT4.Moduli.RetardedString.FiniteMass
open Matrix Finset
def mass(T L z:ℝ):ℝ:=T*L^2/z
def red(X:Trajectory)(z s:ℝ):ℝ:=Real.sqrt (1-z^2*acc2 X s)
def velocity(X:Trajectory)(z s:ℝ):V:=fun μ↦timeTan X s z μ/red X z s
def force(T L z:ℝ)(X:Trajectory)(s:ℝ):V:=fun μ↦outward T L X s z μ/red X z s
def F2(T L z:ℝ)(X:Trajectory)(s:ℝ):ℝ:=minkowski4 (force T L z X s) (force T L z X s)
def linearU(X:Trajectory)(s a b:ℝ):V:=fun μ↦a*X.u s μ+b*X.a s μ
theorem gram(X:Trajectory)(s a b c d:ℝ):
    minkowski4 (linearU X s a b) (linearU X s c d)= -a*c+b*d*acc2 X s:=by
  have e:minkowski4 (linearU X s a b) (linearU X s c d)=
      a*c*minkowski4 (X.u s) (X.u s)+a*d*minkowski4 (X.u s) (X.a s)+
      b*c*minkowski4 (X.a s) (X.u s)+b*d*minkowski4 (X.a s) (X.a s):=by
    unfold minkowski4 linearU;simp only [mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
  rw [e,symmetric (X.a s) (X.u s),orthogonal,X.proper,acc2];ring
theorem proper_red(X:Trajectory)(z s:ℝ)(tim:z^2*acc2 X s<1):
    0<red X z s ∧ (red X z s)^2=1-z^2*acc2 X s:=⟨Real.sqrt_pos_of_pos (by linarith),Real.sq_sqrt (by linarith)⟩
theorem v_linear(X:Trajectory)(z s:ℝ):velocity X z s=linearU X s (1/red X z s) (z/red X z s):=by
  funext i;simp [velocity,linearU,timeTan];ring
theorem force_formula(T:ℝ){L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ):
    force T L z X s=linearU X s (mass T L z*z*acc2 X s/red X z s) (mass T L z/red X z s):=by
  funext i;rw [force,outward,(horizontal_rows hL hz X s i).2];unfold linearU mass;field_simp;ring
theorem endpoint_invariants(T:ℝ){L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(tim:z^2*acc2 X s<1):
    minkowski4 (velocity X z s) (velocity X z s)= -1 ∧
    minkowski4 (force T L z X s) (velocity X z s)=0 ∧ F2 T L z X s=(mass T L z)^2*acc2 X s:=by
  have r:=proper_red X z s tim
  rw [F2,v_linear,force_formula T hL hz,gram,gram,gram]
  constructor
  · field_simp [r.1.ne'];linear_combination r.2
  · constructor
    · ring
    · field_simp [r.1.ne'];rw [r.2];ring
theorem critical_force {T L z:ℝ}(hT:0<T)(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(tim:z^2*acc2 X s<1):
    F2 T L z X s<(mass T L z/z)^2:=by
  have m:0<mass T L z:=by unfold mass;positivity
  rw [(endpoint_invariants T hL hz X s tim).2.2,div_pow,lt_div_iff₀ (sq_pos_of_pos hz)]
  nlinarith only [mul_lt_mul_of_pos_left tim (sq_pos_of_pos m)]
def denom(T L z:ℝ)(X:Trajectory)(s:ℝ):ℝ:=1-z^2*F2 T L z X s/(mass T L z)^2
def dressed(T L z:ℝ)(X:Trajectory)(s:ℝ)(μ:Fin 4):ℝ:=
  (mass T L z*velocity X z s μ-z*force T L z X s μ)/Real.sqrt (denom T L z X s)
def radiated(T L z:ℝ)(X:Trajectory)(s:ℝ)(μ:Fin 4):ℝ:=
  (z/mass T L z)*F2 T L z X s/(denom T L z X s)*
    (velocity X z s μ-z/mass T L z*force T L z X s μ)
theorem power_denom {T L z:ℝ}(hT:0<T)(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(tim:z^2*acc2 X s<1):
    denom T L z X s=(red X z s)^2:=by
  have m:mass T L z≠0:=by unfold mass;positivity
  rw [denom,(endpoint_invariants T hL hz X s tim).2.2,(proper_red X z s tim).2];field_simp
theorem unmix{T L z:ℝ}(hT:0<T)(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(tim:z^2*acc2 X s<1)(μ:Fin 4):
    velocity X z s μ-z/mass T L z*force T L z X s μ=red X z s*X.u s μ:=by
  have m:mass T L z≠0:=by unfold mass;positivity
  have r:=proper_red X z s tim
  rw [v_linear,force_formula T hL hz];unfold linearU;field_simp [m,r.1.ne'];rw [r.2];ring
theorem endpoint_momentum{T L z:ℝ}(hT:0<T)(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(tim:z^2*acc2 X s<1)(μ:Fin 4):
    dressed T L z X s μ=mass T L z*X.u s μ:=by
  have m:mass T L z≠0:=by unfold mass;positivity
  have r:=proper_red X z s tim
  rw [dressed,power_denom hT hL hz X s tim,Real.sqrt_sq r.1.le]
  have e:=unmix hT hL hz X s tim μ
  calc
    _=mass T L z*(velocity X z s μ-z/mass T L z*force T L z X s μ)/red X z s:=by field_simp [m] <;> ring
    _=_:=by rw [e];field_simp [r.1.ne']
theorem finite_radiation {T L z:ℝ}(hT:0<T)(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(tim:z^2*acc2 X s<1)(μ:Fin 4):
    radiated T L z X s μ=radiation T L X s z μ/red X z s:=by
  have m:mass T L z≠0:=by unfold mass;positivity
  have r:=proper_red X z s tim
  rw [radiated,unmix hT hL hz X s tim,power_denom hT hL hz X s tim,
    (endpoint_invariants T hL hz X s tim).2.2,emitted_four T hL hz]
  unfold mass;field_simp [r.1.ne'] <;> ring
#print axioms endpoint_invariants
#print axioms critical_force
#print axioms endpoint_momentum
#print axioms finite_radiation
end AdS5CFT4.Moduli.RetardedString.FiniteMass
