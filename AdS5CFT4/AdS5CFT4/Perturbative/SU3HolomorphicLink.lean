import AdS5CFT4.Perturbative.SO6FullVertex

/-! Actual closed holomorphic SU(3) scalar subsector inside the
six real scalars. Independent third complex polarization, not
the already checked two-letter subsector. The one-loop UV graph
content and protected trace Ward condition are inherited inputs
from SO6FullVertex. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU3Chain
open Complex Matrix AdS5CFT4.SUSY.Polarized
open scoped BigOperators
abbrev Flavor:=Fin 3

def scalarPolar (a:Flavor):Source:=
  if a=0 then ![1,I,0,0,0,0] else if a=1 then ![0,0,1,I,0,0] else ![0,0,0,0,1,I]

theorem scalar_polar_null (a b:Flavor):dot6 (scalarPolar a) (scalarPolar b)=0:=by
  fin_cases a <;>fin_cases b <;>norm_num [dot6,scalarPolar,Fin.sum_univ_succ,Complex.I_sq]

theorem scalar_read_norm (a b:Flavor):
    (∑i:Fin 6,star (scalarPolar a i)*scalarPolar b i)=if a=b then 2 else 0:=by
  fin_cases a <;>fin_cases b <;>norm_num [scalarPolar,Fin.sum_univ_succ,Complex.I_sq]

def embed (f:Flavor→ℂ):Source:=fun i=>∑a:Flavor,f a*scalarPolar a i

theorem embed_read (f:Flavor→ℂ)(a:Flavor):
    ∑i:Fin 6,star (scalarPolar a i)*embed f i=2*f a:=by
  unfold embed
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have E(b:Flavor):(∑ i:Fin 6,star (scalarPolar a i)*(f b*scalarPolar b i))=
      f b*(∑i:Fin 6,star (scalarPolar a i)*scalarPolar b i):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [E,scalar_read_norm]
  rw [Finset.sum_eq_single a] <;>simp_all
  ring

theorem embed_injective:Function.Injective embed:=by
  intro f g H
  funext a
  have E:=congrArg (fun u:Source=>∑i:Fin 6,star (scalarPolar a i)*u i) H
  simp only [embed_read] at E
  linear_combination (1/2:ℂ)*E

theorem embed_null(f g:Flavor→ℂ):dot6 (embed f) (embed g)=0:=by
  unfold dot6 embed
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  rw [show (∑ x:Fin 6,f b*scalarPolar b x*(g a*scalarPolar a x))=f b*g a*dot6 (scalarPolar b) (scalarPolar a) by
    unfold dot6
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring,scalar_polar_null,mul_zero]

theorem actual_graph_link {ι:Type*}[Fintype ι][DecidableEq ι] {i j:ι}(h:i≠j)
    (P:SO6.Residual)(W:SO6.physical_ward P ι)(a b:Flavor):
    SO6.graphs P (SO6.pure (scalarPolar a) (scalarPolar b))=
      (2:ℂ) • (SO6.pure (scalarPolar a) (scalarPolar b)-
        SO6.pure (scalarPolar b) (scalarPolar a)):=
  SO6.holomorphic_spin_chain h P W (scalar_polar_null a b)

theorem on_holomorphic_span {ι:Type*}[Fintype ι][DecidableEq ι] {i j:ι}(h:i≠j)
    (P:SO6.Residual)(W:SO6.physical_ward P ι)(f g:Flavor→ℂ):
    SO6.graphs P (SO6.pure (embed f) (embed g))=
      (2:ℂ) • (SO6.pure (embed f) (embed g)-SO6.pure (embed g) (embed f)):=
  SO6.holomorphic_spin_chain h P W (embed_null f g)

#print axioms actual_graph_link
#print axioms on_holomorphic_span
#print axioms embed_injective
end AdS5CFT4.Perturbative.SU3Chain
