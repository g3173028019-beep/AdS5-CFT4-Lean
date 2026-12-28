import AdS5CFT4.Protected.GlobalContactFockAnnihilation
import AdS5CFT4.Protected.AdjointGaussian
/-! Actual primary Fock state with arbitrary nonzero
normalization factors of the one-particle descendant
modes. The local annihilation packet is constrained by
the actual wavefunction, so normalization cannot create
a spurious coincidence cancellation. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open MvPolynomial Finset Complex
open scoped Classical

def mirror{l:ℕ}(k:Fin (l+1)):Fin (l+1):=⟨l-k,by omega⟩
def primaryState(d l:ℕ)(s:Fin (l+1)→ℂ):P (Fin (l+1)):=
 ∑k:Fin (l+1),C (pc d k (mirror k)*s k*s (mirror k))*X k*X (mirror k)

theorem actual_primary_annih(d l:ℕ)(hd:0<d)(hl:0<l)(v:Vec)(z:Ambient)(hz:z.1≠0)
 (s f:Fin (l+1)→ℂ)(h:∀k:Fin (l+1),s k*f k=wave d k v z):
 annih f (annih f (primaryState d l s))=0:=by
 unfold primaryState
 simp_rw [annih_sum,actual_double_annih]
 have E(k:Fin (l+1)):
 2*(pc d k (mirror k)*s k*s (mirror k))*f k*f (mirror k)=
 2*(pc d k (l-k)*wave d k v z*wave d (l-k) v z):=by
   have J:((mirror k:Fin (l+1)):ℕ)=l-k:=rfl
   rw [←J,←h k,←h (mirror k)];ring
 simp_rw [E,←map_sum]
 rw [←mul_sum]
 have Q:(∑k:Fin (l+1),pc d k (l-k)*wave d k v z*wave d (l-k) v z)=paired d l v z z:=by
   unfold paired
   exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>pc d k (l-k)*wave d k v z*wave d (l-k) v z) (l+1)
 rw [Q,actual_coincident_zero d l hd hl v z hz,mul_zero,map_zero]

theorem zero_contact(d l:ℕ)(hd:0<d)(hl:0<l)(v:Vec)(z:Ambient)(hz:z.1≠0)
 (s f:Fin (l+1)→ℂ)(h:∀k:Fin (l+1),s k*f k=wave d k v z):
 localNumberPreserving f (primaryState d l s)=0:=by
 unfold localNumberPreserving
 rw [actual_primary_annih d l hd hl v z hz s f h,mul_zero]

def endpointPacket(l:ℕ)(i:Fin (l+1)):ℂ:=if i=0∨i=Fin.last l then 1 else 0

theorem nonzero_even_primary(d l:ℕ)(hd:0<d)(hl:0<l)(he:Even l)
 (s:Fin (l+1)→ℂ)(hs:∀i,s i≠0):
 primaryState d l s≠0:=by
 intro H
 have E:annih (endpointPacket l) (annih (endpointPacket l) (primaryState d l s))=0:=by
   rw [H];simp [annih]
 unfold primaryState at E
 simp_rw [annih_sum,actual_double_annih] at E
 have M:mirror (0:Fin (l+1))=Fin.last l:=by ext;simp [mirror]
 have N:mirror (Fin.last l)=0:=by ext;simp [mirror]
 have Z:(0:Fin (l+1))≠Fin.last l:=by intro H;have J:=congrArg Fin.val H;exact hl.ne (by simpa using J)
 have S:(∑k:Fin (l+1),C (σ:=Fin (l+1)) (2*(pc d k (mirror k)*s k*s (mirror k))*endpointPacket l k*endpointPacket l (mirror k)))=
    C (2*(pc d 0 l*s 0*s (Fin.last l)))+C (2*(pc d l 0*s (Fin.last l)*s 0)):=by
   let T:Finset (Fin (l+1)):={0,Fin.last l}
   rw [←sum_subset (s₁:=T) (s₂:=univ)]
   · simp [T,Z,M,N,endpointPacket]
   · exact subset_univ _
   · intro k _ hk
     have h0:k≠0:=fun h=>hk (by simp [T,h])
     have hj:k≠Fin.last l:=fun h=>hk (by simp [T,h])
     simp [endpointPacket,h0,hj]
 rw [S,←map_add] at E
 have R:pc d 0 l=pc d l 0:=exchange_even d 0 l (by simpa using he)
 have Q:2*(pc d 0 l*s 0*s (Fin.last l))+2*(pc d l 0*s (Fin.last l)*s 0)=0:=
   (C_injective (Fin (l+1)) ℂ) (by simpa using E)
 rw [←R] at Q
 have J:2*(pc d 0 l*s 0*s (Fin.last l))+2*(pc d 0 l*s (Fin.last l)*s 0)=
      4*pc d 0 l*s 0*s (Fin.last l):=by ring
 rw [J] at Q
 exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pc_nonzero d 0 l hd)) (hs 0)) (hs _)) Q

#print axioms actual_primary_annih
#print axioms zero_contact
#print axioms nonzero_even_primary
end AdS5CFT4.Protected.GlobalContactSpin
