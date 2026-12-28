import AdS5CFT4.Moduli.WeakThermalScalarLimit
import AdS5CFT4.Moduli.VectorHiggs

/-! Independent one-loop scalar screening mass from the original
finite-color Coulomb W spectrum and the actual massive thermal
pressure. Sum over ordered color directions; the massless center
and diagonal terms cancel in the thermal potential difference.
At this order the result is λ T² in gYM²=2g² matrix convention.
No perturbative higher-loop or quantum non-renormalization claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.WeakThermal
open Real Filter Finset Set
open scoped BigOperators Topology

theorem pairSquares {N:ℕ}(v:Fin N→ℝ):
    (∑a:Fin N,∑b:Fin N,(v a-v b)^2)=
      2*(N:ℝ)*(∑a:Fin N,(v a)^2)-2*(∑a:Fin N,v a)^2:=by
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul]
  simp
  simp only [←mul_sum,←sum_mul]
  ring

theorem actual_mass_sum {N:ℕ}(x:Positions N)(tr:∀I:Fin 6,∑a:Fin N,x a I=0):
    (∑a:Fin N,∑b:Fin N,massSq (displacement x a b))=
      2*(N:ℝ)*(∑a:Fin N,∑I:Fin 6,(x a I)^2):=by
  unfold massSq displacement
  calc
    _=∑a:Fin N,∑I:Fin 6,∑b:Fin N,(x a I-x b I)^2:=by
      apply sum_congr rfl
      intro a _
      exact sum_comm
    _=∑I:Fin 6,∑a:Fin N,∑b:Fin N,(x a I-x b I)^2:=sum_comm
    _=∑I:Fin 6,2*(N:ℝ)*(∑a:Fin N,(x a I)^2):=by
      apply sum_congr rfl
      intro I _
      rw [pairSquares,tr I,zero_pow (by decide : 2≠0),mul_zero,sub_zero]
    _=_:=by rw [←mul_sum,sum_comm]

def potential {N:ℕ}(k t:ℝ)(x:Positions N):ℝ:=
   -(∑a:Fin N,∑b:Fin N,pressure k (t*massSq (displacement x a b)))

theorem one_root_response {k d:ℝ}(kp:0<k)(dn:0≤d):
    Tendsto (fun t=>(pressure k 0-pressure k (t*d))/t) (𝓝[>]0)
      (𝓝 (d/(2*k^2))) :=by
  rcases eq_or_lt_of_le dn with h|h
  · simp [←h]
  · have R:Tendsto (fun t:ℝ=>t*d) (𝓝[>]0) (𝓝[>]0):=by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (tendsto_id.mul_const d : Tendsto _ (𝓝 (0:ℝ)) _).mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with t ht using (mul_pos ht h)
    have H:=((actual_pressure_derivative kp).comp R).const_mul (-d)
    rw [show -d*(-1/(2*k^2))=d/(2*k^2) by ring] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with t ht
    simp only [Function.comp_apply]
    field_simp [(show 0<t from ht).ne',h.ne'] <;>ring

private theorem limit_sum {ι:Type*}(s:Finset ι)(f:ι→ℝ→ℝ)(a:ι→ℝ)
    (H:∀i∈s,Tendsto (f i) (𝓝[>] (0:ℝ)) (𝓝 (a i))):
    Tendsto (fun t=>∑i∈s,f i t) (𝓝[>]0) (𝓝 (∑i∈s,a i)):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    simp only [Finset.sum_insert hi]
    exact (H i (mem_insert_self _ _)).add (ih (fun j hj=>H j (mem_insert_of_mem hj)))

theorem actual_color_response {N:ℕ}{k:ℝ}(kp:0<k)(x:Positions N)
    (tr:∀I:Fin 6,∑a:Fin N,x a I=0):
    Tendsto (fun t=>(potential k t x-potential k 0 x)/t) (𝓝[>]0)
      (𝓝 ((N:ℝ)/k^2*(∑a:Fin N,∑I:Fin 6,(x a I)^2))) :=by
  have H(a b:Fin N):Tendsto (fun t=>(pressure k 0-pressure k (t*massSq (displacement x a b)))/t)
      (𝓝[>]0) (𝓝 (massSq (displacement x a b)/(2*k^2))):=
    one_root_response kp (by unfold massSq;positivity)
  have R:=limit_sum (univ:Finset (Fin N)) _ _
    (fun a _=>limit_sum (univ:Finset (Fin N)) _ _ (fun b _=>H a b))
  have E:(∑a:Fin N,∑b:Fin N,massSq (displacement x a b)/(2*k^2))=
      (N:ℝ)/k^2*(∑a:Fin N,∑I:Fin 6,(x a I)^2):=by
    simp_rw [div_eq_mul_inv,←sum_mul]
    rw [actual_mass_sum x tr]
    ring
  rw [E] at R
  apply R.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with t ht
  unfold potential
  simp_rw [div_eq_mul_inv,←sum_mul,sum_sub_distrib,zero_mul]
  ring

theorem thermal_mass (N:ℕ){g k:ℝ}(g0:g≠0)(x:Positions N):
    (N:ℝ)/k^2*(∑a:Fin N,∑I:Fin 6,(x a I)^2)=
      (2*g^2*(N:ℝ)/k^2)/(2*g^2)*(∑a:Fin N,∑I:Fin 6,(x a I)^2):=by
  field_simp [g0] <;>ring

#print axioms actual_mass_sum
#print axioms one_root_response
#print axioms actual_color_response
#print axioms thermal_mass
end AdS5CFT4.Moduli.WeakThermal
