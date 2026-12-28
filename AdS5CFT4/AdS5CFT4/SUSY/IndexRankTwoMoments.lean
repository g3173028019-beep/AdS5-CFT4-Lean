import AdS5CFT4.SUSY.IndexWeylHaar
/-! # True rank-two adjoint character Haar moments
These are actual compact SU(2) gauge integrals, computed by the reused
torus Fourier projection with the Weyl factor. In particular the cubic
moment and the mixed winding moment cannot be replaced by independent
unconstrained Cartan zero-mode counts. They enter the first finite-colour
corrections of the physical index. -/
noncomputable section
namespace AdS5CFT4.SUSY.IndexHaar
def A(x:Tor 2):ℂ:=adj 1 x
def B(x:Tor 2):ℂ:=adj 2 x
def C3(x:Tor 2):ℂ:=adj 3 x
theorem single(n:ℤ):project (adj (N:=2) n)=((frequencies n).map coeff).sum:=by
  rw [show adj (N:=2) n=evalL (frequencies n) from funext (adj_modes n),projection]
theorem square:project (fun x:Tor 2↦A x^2)=1:=by
  have F: (fun x:Tor 2↦A x^2)=evalL (prodL (frequencies 1) (frequencies 1)):=by
    ext x;rw [product];simp [A,adj_modes,pow_two]
  rw [F,projection];norm_num [prodL,frequencies,coeff,List.flatMap,List.sum_cons]
theorem mixed:project (fun x:Tor 2↦A x*B x)= -1:=by
  have F: (fun x:Tor 2↦A x*B x)=evalL (prodL (frequencies 1) (frequencies 2)):=by
    ext x;rw [product];simp [A,B,adj_modes]
  rw [F,projection];norm_num [prodL,frequencies,coeff,List.flatMap,List.sum_cons]
theorem cube:project (fun x:Tor 2↦A x^3)=1:=by
  have F: (fun x:Tor 2↦A x^3)=evalL (prodL (prodL (frequencies 1) (frequencies 1)) (frequencies 1)):=by
    ext x;rw [product,product];simp [A,adj_modes,pow_succ]
  rw [F,projection];norm_num [prodL,frequencies,coeff,List.flatMap,List.sum_cons]
theorem singles:project A=0 ∧ project B=1 ∧ project C3=1:=by
  unfold A B C3;rw [single,single,single];norm_num [frequencies,coeff]
#print axioms cube
#print axioms mixed
#print axioms singles
end AdS5CFT4.SUSY.IndexHaar
