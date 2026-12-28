import Mathlib
noncomputable section
open Finset Real
open scoped BigOperators
namespace AdS5CFT4.Moduli.CenterHolonomyMomentum

def idx {N:ℕ}(j:Fin N)(p:Fin N×ℤ):ℤ:=(N:ℤ)*p.2+(p.1.val:ℤ)-(j.val:ℤ)
theorem index_inj {N:ℕ}(hN:0<N)(j:Fin N):Function.Injective (idx j):=by
  rintro ⟨i,n⟩ ⟨k,m⟩ H
  have Ni:(0:ℤ) ≤ N:=by positivity
  have i0:(0:ℤ) ≤ i.val:=by positivity
  have k0:(0:ℤ) ≤ k.val:=by positivity
  have iN:(i.val:ℤ)<N:=by exact_mod_cast i.isLt
  have kN:(k.val:ℤ)<N:=by exact_mod_cast k.isLt
  have D:(N:ℤ)*(n-m)=(k.val:ℤ)-(i.val:ℤ):=by
    unfold idx at H;dsimp only at H
    linear_combination H
  have E:n=m:=by
    by_contra C
    rcases lt_or_gt_of_ne C with Q|Q
    · have S:=mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ m-n by omega) Ni
      nlinarith only [S,D,i0,k0,iN,kN]
    · have S:=mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n-m by omega) Ni
      nlinarith only [S,D,i0,k0,iN,kN]
  have F:(i.val:ℤ)=k.val:=by rw [E,sub_self,mul_zero] at D;linarith
  exact Prod.ext (Fin.ext (by exact_mod_cast F)) E

theorem index_surj {N:ℕ}(hN:0<N)(j:Fin N):Function.Surjective (idx j):=by
  intro m
  have Np:0<(N:ℤ):=by exact_mod_cast hN
  let a:ℤ:=m+j.val
  let r:ℤ:=a%(N:ℤ)
  have r0:0 ≤ r:=Int.emod_nonneg _ Np.ne'
  have rN:r<(N:ℤ):=Int.emod_lt_of_pos _ Np
  have R:(r.toNat:ℤ)=r:=Int.toNat_of_nonneg r0
  let i:Fin N:=⟨r.toNat,by omega⟩
  refine ⟨(i,a/(N:ℤ)),?_⟩
  change (N:ℤ)*(a/(N:ℤ))+(r.toNat:ℤ)-(j.val:ℤ)=m
  rw [R]
  have H:=Int.emod_add_mul_ediv a (N:ℤ)
  dsimp [r,a] at *
  linarith only [H]

def modeEquiv {N:ℕ}(hN:0<N)(j:Fin N):(Fin N×ℤ)≃ℤ:=Equiv.ofBijective (idx j) ⟨index_inj hN j,index_surj hN j⟩

def momentum {N:ℕ}(L:ℝ)(j:Fin N)(p:Fin N×ℤ):ℝ:=2*π/L*((p.2:ℝ)+((p.1.val:ℝ)-(j.val:ℝ))/(N:ℝ))
theorem actual_momentum {N:ℕ}(hN:0<N){L:ℝ}(hL:0<L)(j:Fin N)(p:Fin N×ℤ):
    momentum L j p=2*π/((N:ℝ)*L)*(idx j p:ℝ):=by
  unfold momentum idx
  push_cast
  field_simp [hL.ne',show (N:ℝ)≠0 by exact_mod_cast hN.ne'] <;>ring

def adjTrace(N:ℕ)(L:ℝ)(f:ℝ→ℝ):ℝ:=∑ j:Fin N,∑'p:Fin N×ℤ,f (momentum L j p)
theorem actual_trace {N:ℕ}(hN:0<N){L:ℝ}(hL:0<L)(f:ℝ→ℝ):
    adjTrace N L f=(N:ℝ)*(∑'m:ℤ,f (2*π/((N:ℝ)*L)*(m:ℝ))):=by
  unfold adjTrace
  simp_rw [actual_momentum hN hL]
  calc _=∑ j:Fin N,∑'m:ℤ,f (2*π/((N:ℝ)*L)*(m:ℝ)):=by
         apply sum_congr rfl;intro j _
         exact (modeEquiv hN j).tsum_eq (fun m=>f (2*π/((N:ℝ)*L)*(m:ℝ)))
       _=_:=by simp [nsmul_eq_mul]

def suTrace(N:ℕ)(L:ℝ)(f:ℝ→ℝ):ℝ:=adjTrace N L f-∑'n:ℤ,f (2*π/L*(n:ℝ))
theorem actual_su_trace {N:ℕ}(hN:0<N){L:ℝ}(hL:0<L)(f:ℝ→ℝ):
    suTrace N L f=(N:ℝ)*(∑'m:ℤ,f (2*π/((N:ℝ)*L)*(m:ℝ)))-∑'n:ℤ,f (2*π/L*(n:ℝ)):=by
  unfold suTrace;rw [actual_trace hN hL]

theorem actual_vertex {N:ℕ}(L:ℝ)(i j k:Fin N)(n m:ℤ):
    momentum L j (i,n)+momentum L k (j,m)=momentum L k (i,n+m):=by
  unfold momentum;dsimp only;push_cast;ring

theorem first_fractional {N:ℕ}(hN:0<N){L:ℝ}(hL:0<L)(j:Fin N):
    ∃p:Fin N×ℤ,momentum L j p=2*π/((N:ℝ)*L):=by
  obtain ⟨p,H⟩:=index_surj hN j 1
  exact ⟨p,by rw [actual_momentum hN hL,H];simp⟩

theorem actual_dual_array {N:ℕ}(hN:0<N)(j:Fin N)(L z:ℝ)(f:ℝ→ℝ):
    (∑'p:Fin N×ℤ,f (z+L*((p.2:ℝ)+((p.1.val:ℝ)-(j.val:ℝ))/(N:ℝ))))=
    ∑'m:ℤ,f (z+(L/(N:ℝ))*(m:ℝ)):=by
  have E:(fun p:Fin N×ℤ=>f (z+L*((p.2:ℝ)+((p.1.val:ℝ)-(j.val:ℝ))/(N:ℝ))))=
      fun p=>f (z+(L/(N:ℝ))*(idx j p:ℝ)):=by
    funext p;congr 1;unfold idx;push_cast
    field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne'] <;>ring
  rw [E]
  exact (modeEquiv hN j).tsum_eq (fun m=>f (z+(L/(N:ℝ))*(m:ℝ)))
#print axioms index_inj
#print axioms index_surj
#print axioms actual_momentum
#print axioms actual_trace
#print axioms actual_su_trace
#print axioms actual_vertex
#print axioms actual_dual_array
end AdS5CFT4.Moduli.CenterHolonomyMomentum
