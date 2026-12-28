import AdS5CFT4.Perturbative.SU3CanonicalRow

/-! Read an actual word by counting its leading vacuum run, then
the vacuum gap after the first impurity. Both flavor amplitudes
are kept; in particular XY and YX are not identified. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU3Chain

def skipVacuum : Word→ℕ×Word
  | []=>(0,[])
  | a::w=>if a=0 then ((skipVacuum w).1+1,(skipVacuum w).2) else (0,a::w)

theorem skip_two(n:ℕ)(a:Flavor)(h:a≠0)(w:Word):
    skipVacuum (zeros n++a::w)=(n,a::w):=by
  induction n with
  | zero=>simp [zeros,skipVacuum,h]
  | succ n ih=>simp [zeros_succ,List.cons_append,skipVacuum,ih]

abbrev Amp:=Flavor→Flavor→ℂ
def swapAmp(A:Amp):Amp:=fun a b=>A b a

def wave (x y:ℂ)(A B:Amp)(a b:Flavor)(n m:ℕ):ℂ:=
  A a b*x^n*y^m+B a b*y^n*x^m

def waveRead (x y:ℂ)(A B:Amp)(w:Word):ℂ:=
  let p:=skipVacuum w
  let q:=skipVacuum p.2.tail
  wave x y A B (p.2.headD 0) (q.2.headD 0) p.1 (p.1+q.1+1)

theorem waveRead_word (x y:ℂ)(A B:Amp)(l g r:ℕ){a b:Flavor}(ha:a≠0)(hb:b≠0):
    waveRead x y A B (twoWord l g r a b)=wave x y A B a b l (l+g+1):=by
  have E:twoWord l g r a b = zeros l++a::(zeros g++b::zeros r):=by
    simp [twoWord,List.append_assoc]
  simp only [waveRead,E,skip_two l a ha,List.tail_cons,skip_two g b hb,List.headD_cons]

def energy(x y:ℂ):ℂ:=4-x-x⁻¹-y-y⁻¹

theorem wave_free (x y:ℂ)(hx:x≠0)(hy:y≠0)(A B:Amp)
    (a b:Flavor)(n m:ℕ):
    4*wave x y A B a b (n+1) (m+1)
    -wave x y A B a b n (m+1)
    -wave x y A B a b (n+2) (m+1)
    -wave x y A B a b (n+1) m
    -wave x y A B a b (n+1) (m+2)
      =energy x y*wave x y A B a b (n+1) (m+1):=by
  simp only [wave,energy,pow_succ]
  field_simp [hx,hy]
  <;>ring

theorem wave_contact (x y:ℂ)(hx:x≠0)(hy:y≠0)(A B:Amp)
    (a b:Flavor)(n:ℕ):
    3*wave x y A B a b (n+1) (n+2)
    -wave x y A B a b n (n+2)
    -wave x y A B b a (n+1) (n+2)
    -wave x y A B a b (n+1) (n+3)
    -energy x y*wave x y A B a b (n+1) (n+2)
      = x^(n+1)*y^(n+1)*
        ((1+x*y)*(A a b+B a b)-y*(A a b+A b a)-x*(B a b+B b a)):=by
  simp only [wave,energy,pow_succ]
  field_simp [hx,hy]
  <;>ring

theorem real_chain_free (x y:ℂ)(hx:x≠0)(hy:y≠0)(A B:Amp)
    (l g r:ℕ){a b:Flavor}(ha:a≠0)(hb:b≠0):
    closedRow (twoWord (l+1) (g+1) (r+1) a b) (waveRead x y A B)=
      energy x y*waveRead x y A B (twoWord (l+1) (g+1) (r+1) a b):=by
  rw [canonical_separated]
  simp_rw [waveRead_word x y A B _ _ _ ha hb]
  have h1:(l+1)+(g+1)+1=(l+g+2)+1:=by omega
  have h2:l+(g+2)+1=(l+g+2)+1:=by omega
  have h3:(l+2)+g+1=(l+g+2)+1:=by omega
  have h4:(l+1)+g+1=l+g+2:=by omega
  have h5:(l+1)+(g+2)+1=(l+g+2)+2:=by omega
  rw [h1,h2,h3,h4,h5]
  exact wave_free x y hx hy A B a b l (l+g+2)

theorem actual_chain_contact (x y:ℂ)(hx:x≠0)(hy:y≠0)(A B:Amp)
    (l r:ℕ){a b:Flavor}(ha:a≠0)(hb:b≠0):
    closedRow (twoWord (l+1) 0 (r+1) a b) (waveRead x y A B)
      -energy x y*waveRead x y A B (twoWord (l+1) 0 (r+1) a b)=
      x^(l+1)*y^(l+1)*
        ((1+x*y)*(A a b+B a b)-y*(A a b+A b a)-x*(B a b+B b a)):=by
  rw [canonical_contact]
  simp_rw [waveRead_word x y A B _ _ _ ha hb,waveRead_word x y A B _ _ _ hb ha]
  simpa using wave_contact x y hx hy A B a b l

#print axioms real_chain_free
#print axioms actual_chain_contact
end AdS5CFT4.Perturbative.SU3Chain
