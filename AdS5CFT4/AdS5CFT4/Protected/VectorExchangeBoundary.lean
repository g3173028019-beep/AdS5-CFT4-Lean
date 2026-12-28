import AdS5CFT4.Protected.VectorExchangeMaxwell
import AdS5CFT4.Protected.BFSourceResponse
/-! # Actual Maxwell boundary flux and the conserved current three-point tensor
The invariant canonical radial flux is z⁻¹Fᶜᵒᵒʳᵈ_{zi}=z⁻³Fᶠʳᵃᵐᵉ_{0i}.
It is read from the exterior derivative of the solved gauge potential at
three different physical E⁴ positions; sources are two BF-normalized legs. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange
open Real Filter
open scoped Topology

def coord (z:ℝ) (u:E4):P:=Fin.cases z (fun i=>u i)
@[simp] lemma coord0 (z:ℝ) (u:E4):coord z u 0=z:=rfl
@[simp] lemma coordS (z:ℝ) (u:E4) (j:Fin 4):coord z u j.succ=u j:=rfl
lemma qcoord (z r:ℝ) (u v:E4): Q (coord z u) (coord r v)=(z-r)^2+dist u v^2 := by
  unfold Q;rw [Fin.sum_univ_succ];simp only [coord0,coordS,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]

lemma scalar_leg (z:ℝ) (u a:E4):K (coord z u) (coord 0 a)=Contact.Kraw 1 z u a:=by
  rw [K,qcoord,coord0,sub_zero,Contact.Kraw,rpow_one,add_comm]

def flux (z:ℝ) (u a b:E4) (j:Fin 4):=exterior (potential (coord 0 a) (coord 0 b)) (coord z u) 0 j.succ/z^3
def Bdry3 (u a b:E4) (j:Fin 4):=
  ((u j-b j)/dist u b^2-(u j-a j)/dist u a^2)/(dist a b^2*dist u a^2*dist u b^2)
private def slot (z:ℝ) (u a:E4):=z^2+dist u a^2
private def atHeight (z:ℝ) (u a b:E4) (j:Fin 4):=
  ((1-2*z^2/slot z u a)*(u j-b j)/slot z u b-
    (1-2*z^2/slot z u b)*(u j-a j)/slot z u a)/(dist a b^2*slot z u a*slot z u b)

private lemma at_height {z:ℝ} (hz:0<z) (u a b:E4) (j:Fin 4): flux z u a b j=atHeight z u a b j:=by
  have A:0<slot z u a:=by unfold slot;positivity
  have B:0<slot z u b:=by unfold slot;positivity
  rw [flux,field_strength (p:=coord z u) hz (coord0 0 a) (coord0 0 b)]
  unfold wedge grad K v; simp only [qcoord,coord0,coordS,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add,del_self]
  have E:del j.succ 0=0:=by simp [del]
  rw [E];unfold atHeight slot;unfold slot at A B
  field_simp [hz.ne',A.ne',B.ne'] <;> ring

theorem boundary_current {u a b:E4} (ha:u≠a) (hb:u≠b) (d:a≠b) (j:Fin 4):
    Tendsto (fun z=>flux z u a b j) (𝓝[>] (0:ℝ)) (𝓝 (Bdry3 u a b j)):=by
  have A:slot 0 u a≠0:=by simp [slot,(dist_pos.mpr ha).ne']
  have B:slot 0 u b≠0:=by simp [slot,(dist_pos.mpr hb).ne']
  have D:dist a b^2≠0:=pow_ne_zero _ (dist_pos.mpr d).ne'
  have C:ContinuousAt (fun z=>atHeight z u a b j) 0:=by
    unfold atHeight slot;fun_prop (disch:=first | exact A | exact B | exact mul_ne_zero (mul_ne_zero D A) B | unfold slot;fun_prop)
  have V:atHeight 0 u a b j=Bdry3 u a b j:=by simp [atHeight,slot,Bdry3]
  rw [←V];apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z h;exact (at_height h u a b j).symm

end AdS5CFT4.Protected.Witten.VectorExchange
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.boundary_current
