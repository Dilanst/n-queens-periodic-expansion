import ReinasTrayecto.ArbolMeta
import ReinasTrayecto.Ejes
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C b c γ : ℝ}

theorem existeAtomo (h : t < n) (hp : Perfil π t z q C c γ) :
    Nonempty (Ind n (vivas π t z)) := by
  by_contra hn
  have hh := hp.eq _ (activa π h z)
  have he : atomos n (vivas π t z) = ∅ := by
    ext x
    constructor
    swap
    · intro hx; simp at hx
    intro hx
    obtain ⟨i,_⟩ := enum_ex hx
    exact (hn ⟨i⟩).elim
  simp [he] at hh

theorem corresponde (h : t < n)
    {e : Fin n → Ind n (vivas π t z)} {k : Fin n}
    (he : enumera (atomos n (vivas π t z)) (e k) = cuatro (π ⟨t,h⟩) k) :
    q (cuatro (π ⟨t,h⟩) k) = etiquetaReal n (vivas π t z) q (e k) := by
  simp only [etiquetaReal,Function.comp_apply,he]

theorem insercionReal : LeyInsercionReal := by
  intro C b c γ hC hb hc hγ hγ1
  obtain ⟨ε,N,ho,hN⟩ := epsilonUniforme hC hb hc hγ hγ1
  refine ⟨ε,N,ho,?_⟩
  intro n hn hpos t π z q h hz hm hp
  let L := vivas π t z
  have hf := padreReal h.le hz hm hp
  obtain ⟨_,_,hk⟩ := (hN n hn hpos).2.2 (seis π t z) hf
  obtain ⟨j,e,hi,hi',he⟩ := rama π h z (existeAtomo h hp)
  constructor
  · calc
      _ = ∑ k ∈ columnas π t h z, etiquetaReal n L q (e k) :=
        sum_congr rfl fun k hkc => corresponde (e:=e) (q:=q) h (he k hkc).2.1
      _ = ∑ i ∈ (columnas π t h z).image e, etiquetaReal n L q i := (sum_image hi).symm
      _ = 1 := by rw [hi']; exact hf.eq j (mem_univ _)
  · intro k hkc
    obtain ⟨h4,hd,hy⟩ := he k hkc
    obtain ⟨hA,_,hi''⟩ := hk (e k) h4
    rw [accion,hy,cara hA,corresponde (e:=e) (q:=q) h hd]
    exact hi''

theorem arbol : LeyArbol := by
  intro C b c γ hC hb hc hγ hγ1
  obtain ⟨ε,N,_,hN⟩ := epsilonUniforme hC hb hc hγ hγ1
  refine ⟨N,?_⟩
  intro n hn hpos D π Q V hm hr hv
  refine ⟨?_,hv⟩
  intro t h ht z hz hs hF
  have hp := hr t ht z hz hs hF
  have hf := padreReal h.le hz (hm t ht.le) hp
  have hk := ((hN n hn hpos).2.2 (seis π t z) hf).2.2
  obtain ⟨j,e,hi,hi',he⟩ := rama π h z (existeAtomo h hp)
  let L := vivas π t z
  refine ⟨L.card,(atomos n L).card,inc n L,etiquetaReal n L (Q t z),
    polar n L,oblicuas n L,j,e,seis π t z,hf,rfl,hi,hi',?_⟩
  intro k hkc
  obtain ⟨h4,hd,hy⟩ := he k hkc
  refine ⟨h4,?_,?_⟩
  · rw [elige,dif_pos h]
    exact corresponde (e:=e) (q:=Q t z) h hd
  · rw [accion,hy]
    exact cara (hk (e k) h4).1

end
end ReinasTrayecto
