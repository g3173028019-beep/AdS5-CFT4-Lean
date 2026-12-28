import AdS5CFT4.Moduli.CoulombSoftVertex
/-! Standard tree external-line propagator attached to the actual
Cartan-scalar mass vertex. Lorentz signature −+++; common Feynman
phases stripped. No all-diagram soft theorem or factorization assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.SoftRoot
open StaticForce Finset Filter Set
open scoped BigOperators Topology
abbrev Momentum:=Fin 4→ℝ
def mdot(p k:Momentum):ℝ:=∑i:Fin 4,(if i=0 then -1 else 1)*p i*k i

def shiftedMomentum(p k:Momentum)(ε:ℝ):Momentum:=fun i=>p i+ε*k i

def externalDen(M:ℝ)(p k:Momentum)(ε:ℝ):ℝ:=
 mdot (shiftedMomentum p k ε) (shiftedMomentum p k ε)+M^2

theorem actual_pole_den {M:ℝ}(p k:Momentum)(hp:mdot p p= -M^2)(hk:mdot k k=0)(ε:ℝ):
 externalDen M p k ε=2*ε*mdot p k:=by
 have E:mdot (shiftedMomentum p k ε) (shiftedMomentum p k ε)=
  mdot p p+2*ε*mdot p k+ε^2*mdot k k:=by
  unfold mdot shiftedMomentum
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring
 rw [externalDen,E,hp,hk]
 ring

def externalEmission {N:ℕ}(g:ℝ)(x y:Positions N)(a b:Fin N)(p k:Momentum)(ε:ℝ):ℝ:=
 cubicVertex g x y a b / externalDen (physicalMass g x a b) p k ε

theorem pole_residue {N:ℕ}(g:ℝ)(x y:Positions N)(a b:Fin N)(p k:Momentum)
 (hp:mdot p p= -(physicalMass g x a b)^2)(hk:mdot k k=0)(nonparallel:mdot p k≠0)
 {ε:ℝ}(he:ε≠0):
 ε*externalEmission g x y a b p k ε=
   physicalMass g x a b*softGradient g x y a b/mdot p k:=by
 rw [externalEmission,actual_pole_den p k hp hk,cubicVertex]
 field_simp [nonparallel,he] <;> ring

theorem soft_external_limit {N:ℕ}(g:ℝ)(x y:Positions N)(a b:Fin N)(p k:Momentum)
 (hp:mdot p p= -(physicalMass g x a b)^2)(hk:mdot k k=0)(nonparallel:mdot p k≠0)
 {hard regular:ℝ→ℝ}{H R:ℝ}(h: Tendsto hard (𝓝[>]0) (𝓝 H))
 (r:Tendsto regular (𝓝[>]0) (𝓝 R)):
 Tendsto (fun ε=>ε*(externalEmission g x y a b p k ε*hard ε+regular ε))
   (𝓝[>]0) (𝓝 (physicalMass g x a b*softGradient g x y a b/mdot p k*H)):=by
 have J:Tendsto (fun ε=>physicalMass g x a b*softGradient g x y a b/mdot p k*hard ε+
   ε*regular ε) (𝓝[>]0) (𝓝 (physicalMass g x a b*softGradient g x y a b/mdot p k*H)):=by
  have T:Tendsto (fun ε:ℝ=>ε) (𝓝[>]0) (𝓝 0):=nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds.mul h).add (T.mul r)
 apply J.congr'
 filter_upwards [self_mem_nhdsWithin] with ε he
 have ep:0<ε:=he
 rw [mul_add,←mul_assoc,pole_residue g x y a b p k hp hk nonparallel ep.ne']

#print axioms actual_pole_den
#print axioms pole_residue
#print axioms soft_external_limit
end AdS5CFT4.Moduli.SoftRoot
