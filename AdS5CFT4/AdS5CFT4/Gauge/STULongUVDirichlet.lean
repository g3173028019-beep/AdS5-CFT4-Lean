import AdS5CFT4.Gauge.STULongUVSourceRead
/-! Physical boundary source quotient by actual longitudinal
boundary diffeomorphisms, rather than treating all three
metric components as independent physical sources. The two
BF logs and three Maxwell curls survive this quotient. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
abbrev Dirichlet6:=Fin 6→ℂ
def physicalSource(s p:ℂ)(a:UVSources):Dirichlet6:=
  ![s^2*a 2-p^2*a 0-2*s*p*a 1,a 3,a 4,a 5,a 6,a 7]
def boundaryDiffeo(s p t z:ℂ):UVSources:=![2*s*t,-p*t+s*z,2*p*z,0,0,0,0,0]
theorem boundary_dirichlet_invariant(s p t z:ℂ)(a:UVSources):
    physicalSource s p (a+boundaryDiffeo s p t z)=physicalSource s p a:=by
  funext i
  fin_cases i <;>norm_num [physicalSource,boundaryDiffeo,Pi.add_apply] <;>ring
theorem actual_boundary_dirichlet_kernel(s p:ℂ)(sn:s≠0)(pn:p≠0)(a:UVSources):
    physicalSource s p a=0↔∃t z:ℂ,a=boundaryDiffeo s p t z:=by
  constructor
  · intro H
    have H0:=congrFun H (0:Fin 6)
    have H1:=congrFun H (1:Fin 6)
    have H2:=congrFun H (2:Fin 6)
    have H3:=congrFun H (3:Fin 6)
    have H4:=congrFun H (4:Fin 6)
    have H5:=congrFun H (5:Fin 6)
    norm_num [physicalSource] at H0 H1 H2 H3 H4 H5
    refine ⟨a 0/(2*s),a 2/(2*p),?_⟩
    funext i
    fin_cases i <;>norm_num [boundaryDiffeo,H1,H2,H3,H4,H5]
    · field_simp [sn]
    · field_simp [sn,pn];linear_combination -H0
    · field_simp [pn]
  · rintro ⟨t,z,rfl⟩
    have E:=boundary_dirichlet_invariant s p t z 0
    simpa [physicalSource,Pi.zero_apply] using E
theorem physical_source_lin(s p aa bb:ℂ)(a b:UVSources):
    physicalSource s p (aa • a+bb • b)=aa • physicalSource s p a+bb • physicalSource s p b:=by
  funext i
  fin_cases i <;>norm_num [physicalSource,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
def physicalSourceL(s p:ℂ):UVSources→ₗ[ℂ]Dirichlet6 where
  toFun:=physicalSource s p
  map_add' a b:=by simpa using physical_source_lin s p 1 1 a b
  map_smul' c a:=by simpa using physical_source_lin s p c 0 a 0
#print axioms actual_boundary_dirichlet_kernel
end AdS5CFT4.Gauge.STULongDual
