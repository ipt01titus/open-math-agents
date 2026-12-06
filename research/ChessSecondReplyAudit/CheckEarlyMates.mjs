import { Chess } from './chess.mjs'
import { readFileSync } from 'node:fs'

function verifyCensus(lines) {
  const games = lines.trim().split('\n')
  const rows = new Set(games)
  if (rows.size !== 347 || games.length !== rows.size) throw new Error('Repeated or missing game')
  const histories = new Set()
  const losing = new Set()
  const firstBlack = new Map()
  for (const row of games) {
    const board = new Chess()
    const moves = row.split(' ')
    if (moves.length !== 5) throw new Error(row)
    for (const uci of moves) {
      if (!board.move({ from: uci.slice(0, 2), to: uci.slice(2, 4) })) throw new Error(row)
    }
    if (!board.in_checkmate()) throw new Error(row)
    histories.add(moves.slice(0, 3).join(' '))
    losing.add(moves.slice(0, 4).join(' '))
    firstBlack.set(moves[1], 1 + (firstBlack.get(moves[1]) || 0))
  }
  if (histories.size !== 252 || losing.size !== 347) throw new Error('Unexpected counts')
  return { games: rows.size, histories: histories.size, firstBlack: Object.fromEntries([...firstBlack].sort()) }
}

console.log(verifyCensus(readFileSync(new URL('./Mate-am-dritten-Zug.txt', import.meta.url), 'utf8')))
